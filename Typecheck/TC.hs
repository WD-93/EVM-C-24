module Typecheck.TC where

import Util (complainIf,(?))
import AST.DTs (Module(..),Name,dtParams,datatypes)
import Typecheck.TySyn (substTySyns,TySynError())
import Typecheck.FIKS (fiks,FIKSError())
import Typecheck.HM (tcModule,TCModuleError())

import qualified Data.Map as M
import qualified Data.Set as S

--A separate typechecking pass, disentangling it from IR codegen.
--That allows integer literals, tuples and structs to be overloaded.

--Stages:
--1)Type synonym substitution
--Failure modes: tycon not in scope, underapplied tysyn


--2)Kind check
--Ill-kinded types may occur in:
--defun tysigs, exprs, static data types, global types, datatype args.

--3)Type inference
--Function type inference:
--Global type info: funs, static, globals, dts, enums
--Local: return type, vars, localReturn stack
--Can the same algo be used for staticdata as well?
--Once static data has been typechecked, need to convert Con args in static
--data to anonymous staticdatatypes.

data TCError = DupParamsTo String [(Name,[Name])]
             | TySynError TySynError
             | FIKSError (Name,FIKSError)
             | TCModuleError TCModuleError
  deriving (Eq,Ord,Read,Show)
typecheck :: Module -> Either TCError Module
typecheck m = do
  --Check tysyn and datatype lhses are well-formed
  checkDupParams "tysyn" (tysyns m)
  --checkDupParams "datatype" (datatypes m)
  let dts = datatypes $ dtsInfo m
      offenders = M.filter (hasDuplicates . dtParams) dts
  complainIf (not $ M.null offenders)
    $ DupParamsTo "datatype" $ M.toList $ M.map dtParams offenders
  m1 <- substTySyns m ? TySynError
  m2 <- fiks m1 ? FIKSError
  m3 <- tcModule m2 ? TCModuleError
  return m3
  where
    checkDupParams :: String -> M.Map Name ([Name],a) -> Either TCError ()
    checkDupParams decltype nm2args_m =
          let nm2args = M.toList $ M.map fst nm2args_m
              offenders = filter (hasDuplicates . snd)
                          nm2args
          in complainIf (offenders /= [])
             $ DupParamsTo decltype offenders

    hasDuplicates args = length args > S.size (S.fromList args)
