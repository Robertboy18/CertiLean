# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# The checked replacements (patch 0009 and 0011) of the bridge and of this directory, sourced by
# run.sh here and by ../box/run.sh (the import of a Lean run's proof on top of
# ../rocq/ImportStep.v): the lists below, NAME=FILE[:CHECKED] each, and roots_pairs, which sets
# $pairs and $bound, the arguments of ../uint/split.py for an export whose declared constants
# are the lines of $declared (has NAME: whether NAME is one of them).  The comments of run.sh say
# why each list exists and where each file is loaded.
D=_private.Init.Data.String.Decode.0.
U=${D}ByteArray.utf8DecodeChar?.
M=LeanCodegen.CompCert.V318.Concrete.Memory.aligned_eq_false_of_modulus_lt.
# NAME=FILE:CHECKED; $nat use RootNat.v, $u32 RootU32.v as well, $utf8 RootUtf8.v as well (and
# RootU32.v is loaded before them), $int RootInt.v as well.
# UInt64OfBitVecShiftLeft.v, UInt64OfNatAdd.v, UInt64OfNatMul.v and BoxTaggedWordEqTaggedWord.v: Lean's
# proofs (by simp, rfl) convert [2 ^ 64], which the import computes in unary; these keep it a power, with
# RootNat.mod_small or Lean's Nat mod lemmas
# Int64Literals.v for Division.int64_literals (Tactic/Header/SignedArithmetic.lean, the four 64-bit value
# facts), whose Lean proof (rfl) computes 2 ^ 64 in the import's unary arithmetic; the root maps both sides
# to nat and uses lia
# UInt64ToUInt32ToUInt8.v for Lean core's UInt64.toUInt32_toUInt8, whose import overflows the stack: Lean's
# simp proof computes 4294967296 % 256; the root uses Nat.mod_mod_of_dvd at 2 ^ 8 dvd 2 ^ 32 and
# RootNat.mod_small
# The six other core lemmas whose import overflows the stack (UInt64/USize.toUInt32_toUInt16,
# USize.toUInt32_toUInt8 and _toUInt64, UInt8.size_lt_usizeSize, USize.toNat_ofNat_of_lt_32): the same proof
# shapes, with USize.size_eq's two cases (USize_size_eq_checked) for USize.size
# UInt64.toUSize_shiftLeft (Lean's simp converts 64 % 2 ^ 64), on both platforms
# TwoPow32Eq.v and TwoPow64Eq.v for UIntWidth.two_pow_32_eq (Width.lean) and UInt64.two_pow_64_eq
# (Tactic/Header/Word.lean), Lean's rfl at 2 ^ 32 and 2 ^ 64; the roots map both sides to nat and use lia
# (the Int64Literals.v form)
# TwoPow8Eq.v and TwoPow16Eq.v for UInt8.two_pow_8_eq and UInt16.two_pow_16_eq (Tactic/Header/Word.lean:
# UIntType.toNat_add_one's 8- and 16-bit cases), the same form
# UInt64OfNatLTEqOfNat.v and UInt32OfNatAdd.v here, UInt32OfNatLTEqOfNat.v in $u32 and
# UInt32OfNatEqIffModEqToNat.v in $plain: Lean core lemmas of check_sound's closure whose imports time out
# or overflow the stack, as Lean's simp proofs state [2 ^ 32] or [2 ^ 64] as a literal; the roots keep it a
# power (toNat.inj, Nat.mod_add_mod, RootNat.mod_small)
# USizeToUInt64EqModUsizeSizeIff.v, UInt64ToUSizeAdd.v, USizeToBitVecToUInt64.v, UInt64OfBitVecUSizeToBitVec.v,
# UInt64ToUSizeOfNatPrime.v and UInt32SizeLeUSizeSize.v: Lean core lemmas of check_sound's closure whose
# imports time out or overflow the stack; on both platforms (numBits a variable; USize.size by
# USize.size_eq's cases), [2 ^ 64] kept a power and moved to UInt64.size once by a match, literal bounds in
# nat by lia (no rewrite with a closed equation)
# In $nat UInt64OfNatUInt8ToNat.v, UInt64OfNatUInt16ToNat.v, UInt64ToUInt32OfNatPrime.v and
# UInt32OfNatMul.v, in $plain ISizeTwoPowNumBitsLeToInt.v, ISizeToIntLtTwoPowNumBits.v and
# ISizeToInt32ToInt64.v: Lean core lemmas of check_sound's closure whose imports time out at 30 s (or
# overflow the stack); for all arguments, the ISize ones on both platforms (numBits a variable); [2 ^ 64]
# and [2 ^ 32] kept powers (toNat.inj, RootNat.mod_small, Nat.mod_mod_of_dvd), no rewrite with a closed
# equation
# In $nat UInt64ToUSizeShiftLeftMod.v and USizeToUInt64ShiftRight.v, for the Lean core lemmas
# UInt64.toUSize_shiftLeft_mod and USize.toUInt64_shiftRight, whose imports time out at 120 s or overflow
# the stack: for all a b on both platforms (numBits a variable), the shift amounts both b.toNat % numBits by
# RootNat.mod_small and Nat.mod_mod_of_dvd, no rewrite with a closed equation
# In $plain ISizeToIntBmodTwoPowNumBits.v, for the Lean core lemma ISize.toInt_bmod_two_pow_numBits, whose
# import times out at 30 s: for all x on both platforms, BitVec.toInt_bmod_cancel at the width numBits (a
# variable), no case on the platform, no power computed
nat="${U}assemble₂._proof_1=Assemble2Proof1.v:Assemble2Proof1_checked
  ${U}assemble₃._proof_3=Assemble3Proof3.v:Assemble3Proof3_checked
  ${U}assemble₃._proof_4=Assemble3Proof4.v:Assemble3Proof4_checked
  ${U}assemble₃._proof_6=Assemble3Proof6.v:Assemble3Proof6_checked
  ${U}assemble₄._proof_4=Assemble4Proof4.v:Assemble4Proof4_checked
  ${U}assemble₄_eq_some_of_toBitVec._proof_1_8=Assemble4EqSomeOfToBitVec.v:Assemble4EqSomeOfToBitVec_checked
  ${U}assemble₄_eq_some_iff_utf8EncodeChar_eq._proof_1_13=Assemble4EqSomeIff.v:Assemble4EqSomeIff_checked
  ${U}assemble₄._proof_3=Assemble4Proof3.v:Assemble4Proof3_checked
  ${D}Char.toNat_le._proof_1_1=CharToNatLe.v:CharToNatLe_checked
  _private.Lean.Compiler.NameMangling.0.String.digitChar._proof_2=DigitCharProof2.v:DigitCharProof2_checked
  _private.Lean.Compiler.NameMangling.0.String.digitChar._proof_3=DigitCharProof3.v:DigitCharProof3_checked
  LeanCodegen.EmitC.LP64ClightContext.characterValue_lt._proof_1_1=CharacterValueLt.v:CharacterValueLt_checked
  ${M}_proof_1_1=AlignedProof1.v:AlignedProof1_checked
  ${M}_proof_1_14=AlignedProof14.v:AlignedProof14_checked
  LeanCodegen.CompCert.V318.Concrete.Offset.intOfNat_toNat_ofInt._proof_1_2=IntOfNatToNat.v:IntOfNatToNat_checked
  LeanCodegen.CompCert.V318.Concrete.automaticArrayElementOffset_toInt=AutomaticArrayElementOffsetToInt.v:AutomaticArrayElementOffsetToInt_checked
  UInt64.ofNat_toNat=UInt64OfNatToNat.v:UInt64OfNatToNat_checked
  LeanCodegen.CompCert.V318.Concrete.Memory.natOfBytes_bytesOfUInt32=NatOfBytesBytesOfUInt32.v:NatOfBytesBytesOfUInt32_checked
  List.sizeOf_lt_of_mem=SizeOfLtOfMem.v:SizeOfLtOfMem.List_sizeOf_lt_of_mem_checked
  UInt64.ofBitVec_shiftLeft=UInt64OfBitVecShiftLeft.v:UInt64OfBitVecShiftLeft_checked
  UInt64.ofNat_add=UInt64OfNatAdd.v:UInt64OfNatAdd_checked
  UInt64.ofNat_mul=UInt64OfNatMul.v:UInt64OfNatMul_checked
  LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.boxTaggedWord_eq_taggedWord=BoxTaggedWordEqTaggedWord.v:BoxTaggedWordEqTaggedWord_checked
  LeanCodegen.Tactic.Header.Division.int64_literals=Int64Literals.v:Int64LiteralsM.Int64Literals_checked
  LeanCodegen.Runtime.Header.Inline.UIntWidth.two_pow_32_eq=TwoPow32Eq.v:TwoPow32EqM.TwoPow32Eq_checked
  LeanCodegen.Tactic.Header.UInt64.two_pow_64_eq=TwoPow64Eq.v:TwoPow64EqM.TwoPow64Eq_checked
  LeanCodegen.Tactic.Header.UInt8.two_pow_8_eq=TwoPow8Eq.v:TwoPow8EqM.TwoPow8Eq_checked
  LeanCodegen.Tactic.Header.UInt16.two_pow_16_eq=TwoPow16Eq.v:TwoPow16EqM.TwoPow16Eq_checked
  UInt64.toUInt32_toUInt8=UInt64ToUInt32ToUInt8.v:UInt64ToUInt32ToUInt8_checked
  UInt64.toUInt32_toUInt16=UInt64ToUInt32ToUInt16.v:UInt64ToUInt32ToUInt16_checked
  USize.toUInt32_toUInt8=USizeToUInt32ToUInt8.v:USizeToUInt32ToUInt8_checked
  USize.toUInt32_toUInt16=USizeToUInt32ToUInt16.v:USizeToUInt32ToUInt16_checked
  USize.toUInt32_toUInt64=USizeToUInt32ToUInt64.v:USizeToUInt32ToUInt64_checked
  UInt8.size_lt_usizeSize=UInt8SizeLtUSizeSize.v:UInt8SizeLtUSizeSize_checked
  USize.toNat_ofNat_of_lt_32=USizeToNatOfNatOfLt32.v:USizeToNatOfNatOfLt32_checked
  UInt64.toUSize_shiftLeft=UInt64ToUSizeShiftLeft.v:UInt64ToUSizeShiftLeft_checked
  UInt64.ofNatLT_eq_ofNat=UInt64OfNatLTEqOfNat.v:UInt64OfNatLTEqOfNat_checked
  UInt32.ofNat_add=UInt32OfNatAdd.v:UInt32OfNatAdd_checked
  USize.toUInt64_eq_mod_usizeSize_iff=USizeToUInt64EqModUsizeSizeIff.v:USizeToUInt64EqModUsizeSizeIffM.USizeToUInt64EqModUsizeSizeIff_checked
  UInt64.toUSize_add=UInt64ToUSizeAdd.v:UInt64ToUSizeAddM.UInt64ToUSizeAdd_checked
  USize.toBitVec_toUInt64=USizeToBitVecToUInt64.v:USizeToBitVecToUInt64M.USizeToBitVecToUInt64_checked
  UInt64.ofBitVec_uSizeToBitVec=UInt64OfBitVecUSizeToBitVec.v:UInt64OfBitVecUSizeToBitVecM.UInt64OfBitVecUSizeToBitVec_checked
  UInt64.toUSize_ofNat'=UInt64ToUSizeOfNatPrime.v:UInt64ToUSizeOfNatPrimeM.UInt64ToUSizeOfNatPrime_checked
  UInt32.size_le_usizeSize=UInt32SizeLeUSizeSize.v:UInt32SizeLeUSizeSizeM.UInt32SizeLeUSizeSize_checked
  UInt64.toUSize_shiftLeft_mod=UInt64ToUSizeShiftLeftMod.v:UInt64ToUSizeShiftLeftModM.UInt64ToUSizeShiftLeftMod_checked
  USize.toUInt64_shiftRight=USizeToUInt64ShiftRight.v:USizeToUInt64ShiftRightM.USizeToUInt64ShiftRight_checked
  UInt64.ofNat_uInt8ToNat=UInt64OfNatUInt8ToNat.v:UInt64OfNatUInt8ToNatM.UInt64OfNatUInt8ToNat_checked
  UInt64.ofNat_uInt16ToNat=UInt64OfNatUInt16ToNat.v:UInt64OfNatUInt16ToNatM.UInt64OfNatUInt16ToNat_checked
  UInt64.toUInt32_ofNat'=UInt64ToUInt32OfNatPrime.v:UInt64ToUInt32OfNatPrimeM.UInt64ToUInt32OfNatPrime_checked
  UInt32.ofNat_mul=UInt32OfNatMul.v:UInt32OfNatMulM.UInt32OfNatMul_checked"
u32="ByteArray.utf8DecodeChar?.assemble₄._proof_5=Assemble4Proof5.v:Assemble4Proof5_checked
  _private.Lean.Compiler.NameMangling.0.String.digitChar._proof_1=DigitCharProof1.v:DigitCharProof1_checked
  _private.Lean.Compiler.NameMangling.0.String.digitChar._proof_4=DigitCharProof4.v:DigitCharProof4_checked
  ByteArray.utf8DecodeChar?.assemble₂._proof_3=Assemble2Proof3.v:Assemble2Proof3_checked
  ByteArray.utf8DecodeChar?.assemble₃._proof_7=Assemble3Proof7.v:Assemble3Proof7_checked
  UInt32.ofNat_toNat=UInt32OfNatToNat.v:UInt32OfNatToNat_checked
  ${U}val_assemble₁_le=ValAssemble1Le.v:ValAssemble1Le_checked
  ${U}toBitVec_assemble₂Unchecked=ToBitVecAssemble2Unchecked.v:ToBitVecAssemble2Unchecked_checked
  ${U}toBitVec_assemble₃Unchecked=ToBitVecAssemble3Unchecked.v:ToBitVecAssemble3Unchecked_checked
  ${U}toBitVec_assemble₄Unchecked=ToBitVecAssemble4Unchecked.v:ToBitVecAssemble4Unchecked_checked
  _private.Lean.Compiler.NameMangling.0.String.pushHex._f=PushHexF.v:PushHexF_checked
  LeanCodegen.CompCert.V318.Concrete.Memory.word_after_one_byte=WordAfterOneByte.v:WordAfterOneByte_checked
  LeanCodegen.CompCert.V318.Concrete.Memory.word_after_two_bytes=WordAfterTwoBytes.v:WordAfterTwoBytes_checked
  ${U}assemble₄_eq_some_of_toBitVec=Assemble4OfToBitVec.v:Assemble4OfToBitVec_checked
  ${U}le_val_assemble₄=LeValAssemble4.v:LeValAssemble4_checked
  ${U}assemble₃_eq_some_iff_utf8EncodeChar_eq=Assemble3EqSomeIff.v:Assemble3EqSomeIff_checked
  UInt32.ofNatLT_eq_ofNat=UInt32OfNatLTEqOfNat.v:UInt32OfNatLTEqOfNat_checked"
utf8="Char.utf8Size_eq_one_iff=Utf8SizeEqOneIff.v:Utf8SizeEqOneIff_checked
  Char.utf8Size_eq_two_iff=Utf8SizeEqTwoIff.v:Utf8SizeEqTwoIff_checked
  Char.utf8Size_eq_three_iff=Utf8SizeEqThreeIff.v:Utf8SizeEqThreeIff_checked
  Char.utf8Size_eq_four_iff=Utf8SizeEqFourIff.v:Utf8SizeEqFourIff_checked
  String.length_utf8EncodeChar=StringLengthUtf8EncodeChar.v:StringLengthUtf8EncodeChar_checked
  ${U}helper₃=Helper3.v:Helper3_checked
  ${U}assemble₄_eq_some_iff_utf8EncodeChar_eq=Assemble4EncodeIff.v:Assemble4EncodeIff_checked"
# The nine encoder facts String.toBitVec_getElem_utf8EncodeChar_*,
# corollaries of RootEnc.byte (RootEnc.v, @alone after RootNat.v: every constant these files and
# RootNat.v name is in the closure of Lean's proof of each of the nine, so the files load before the
# first of them in any export; RootU32.v and RootUtf8.v name others)
E=${D}String.toBitVec_getElem_utf8EncodeChar_
enc="${E}zero_of_utf8Size_eq_two=EncTwoZero.v:EncTwoZero_checked
  ${E}one_of_utf8Size_eq_two=EncTwoOne.v:EncTwoOne_checked
  ${E}zero_of_utf8Size_eq_three=EncThreeZero.v:EncThreeZero_checked
  ${E}one_of_utf8Size_eq_three=EncThreeOne.v:EncThreeOne_checked
  ${E}two_of_utf8Size_eq_three=EncThreeTwo.v:EncThreeTwo_checked
  ${E}zero_of_utf8Size_eq_four=EncFourZero.v:EncFourZero_checked
  ${E}one_of_utf8Size_eq_four=EncFourOne.v:EncFourOne_checked
  ${E}two_of_utf8Size_eq_four=EncFourTwo.v:EncFourTwo_checked
  ${E}three_of_utf8Size_eq_four=EncFourThree.v:EncFourThree_checked"
# The two decoder facts, with RootDec.v alone (@alone: the closures of Lean's
# proofs of these two lack most constants of RootEnc.v, RootNat.v and RootU32.v)
dec="${U}parseFirstByte_eq_oneMore_iff_toBitVec=ParseFirstByteOneMoreIffBV.v:ParseFirstByteOneMoreIffBV_checked
  ${U}parseFirstByte_eq_twoMore_iff_toBitVec=ParseFirstByteTwoMoreIffBV.v:ParseFirstByteTwoMoreIffBV_checked"
# Replacements that need none of the Root*.v files: USizeToUInt64.v and UInt32ToUSize.v of ../uint use
# UIntBounds.v and USizeSizeLe.v, which $uint loads; EncodeIdentifierCharactersInjective.v,
# ScalarImpureTypeOfOfImpureType.v, AddParameterPreservesVariables.v,
# AddDeclaredLocalPreservesIdentifierAbsence.v, EmittedNatLiteralClightExprLp64.v,
# BoxLiteralArgumentCastProof11.v and CanonicalOfCast.v, whose Lean proofs the import of check_sound's
# closure does not finish within the 120 s Line Timeout or the stack; UInt64OfNatEqIffModEqToNat.v, whose
# Lean proof (by simp) converts [2 ^ 64]; ../uint/UIntLog2.v, one file for UInt64.log2, UInt32.log2,
# UInt16.log2 and UInt8.log2 (an "@alone" group), whose import of UInt64.log2 runs over the 120 s Line Timeout
# ScalarImpureTypeOfOfImpureType.v states its 24 statements over the current Direct.ofImpureType? and
# SupportedType.ofExpr?_eq_some_iff and has no Register line: it replaces nothing (Lean's own proof of the
# theorem is imported); it is compiled at the pair's load point, just before the theorem's line
# ISizeToBitVec64ShiftLeft.v for Lean core ISize.toBitVec64_shiftLeft (Init/Data/SInt/IntToBitVec.lean:445),
# whose import runs over the 120 s Line Timeout (Lean's proof converts 64 : BitVec 64 = BitVec.ofNat 64
# (64 % 2 ^ 64)); for all a b on both platforms, the shift moved along h : System.Platform.numBits = 64 by a
# match at variable widths (BitVec.cast), no closed equation
plain="${U}parseFirstByte_eq_done_iff_toBitVec=ParseFirstByteDoneIff.v:ParseFirstByteDoneIff_checked
  ${U}isInvalidContinuationByte_eq_false_iff_toBitVec=IsInvalidContinuationByteFalseIff.v:IsInvalidContinuationByteFalseIff_checked
  UInt32.toNat_lt=UInt32ToNatLt.v:UInt32_toNat_lt_checked
  ${U}parseFirstByte_eq_oneMore_iff=ParseFirstByteOneMoreIff.v:ParseFirstByteOneMoreIff_checked
  ${U}parseFirstByte_eq_twoMore_iff=ParseFirstByteTwoMoreIff.v:ParseFirstByteTwoMoreIff_checked
  ${U}parseFirstByte_eq_threeMore_iff=ParseFirstByteThreeMoreIff.v:ParseFirstByteThreeMoreIff_checked
  USize.toUInt64._proof_1=USizeToUInt64.v:USize_toUInt64__proof_1_checked
  UInt32.toUSize=UInt32ToUSize.v:UInt32_toUSize_checked
  LeanCodegen.EmitC.LP64ClightContext.encodeIdentifierCharacters_injective=EncodeIdentifierCharactersInjective.v:EncodeIdentifierCharactersInjective_checked
  LeanCodegen.CompCert.V318.Concrete.Runtime.scalarImpureType_of_ofImpureType=ScalarImpureTypeOfOfImpureType.v:ScalarImpureTypeOfOfImpureType_checked
  LeanCodegen.EmitC.ToClight.addParameter_preservesVariables=AddParameterPreservesVariables.v:AddParameterPreservesVariables_checked
  LeanCodegen.EmitC.OwnershipIncrementNames.addDeclaredLocal_preservesIdentifierAbsence=AddDeclaredLocalPreservesIdentifierAbsence.v:AddDeclaredLocalPreservesIdentifierAbsence_checked
  LeanCodegen.EmitC.RuntimeRefinement.emittedNatLiteralClightExpr_lp64=EmittedNatLiteralClightExprLp64.v:EmittedNatLiteralClightExprLp64_checked
  LeanCodegen.CompCert.V318.Concrete.Runtime.boxLiteralArgumentCast._proof_1_1=BoxLiteralArgumentCastProof11.v:BoxLiteralArgumentCastProof11_checked
  LeanCodegen.CompCert.V318.Concrete.Scalar.canonical_of_cast=CanonicalOfCast.v:CanonicalOfCast_checked
  UInt64.ofNat_eq_iff_mod_eq_toNat=UInt64OfNatEqIffModEqToNat.v:UInt64OfNatEqIffModEqToNat_checked
  UInt32.ofNat_eq_iff_mod_eq_toNat=UInt32OfNatEqIffModEqToNat.v:UInt32OfNatEqIffModEqToNat_checked
  UInt64.log2=UIntLog2.v:UInt64_log2_checked
  UInt32.log2=UIntLog2.v:UInt32_log2_checked
  UInt16.log2=UIntLog2.v:UInt16_log2_checked
  UInt8.log2=UIntLog2.v:UInt8_log2_checked
  ISize.toBitVec64_shiftLeft=ISizeToBitVec64ShiftLeft.v:ISizeToBitVec64ShiftLeftM.ISizeToBitVec64ShiftLeft_checked
  ISize.two_pow_numBits_le_toInt=ISizeTwoPowNumBitsLeToInt.v:ISizeTwoPowNumBitsLeToIntM.ISizeTwoPowNumBitsLeToInt_checked
  ISize.toInt_lt_two_pow_numBits=ISizeToIntLtTwoPowNumBits.v:ISizeToIntLtTwoPowNumBitsM.ISizeToIntLtTwoPowNumBits_checked
  ISize.toInt_bmod_two_pow_numBits=ISizeToIntBmodTwoPowNumBits.v:ISizeToIntBmodTwoPowNumBitsM.ISizeToIntBmodTwoPowNumBits_checked
  ISize.toInt32_toInt64=ISizeToInt32ToInt64.v:ISizeToInt32ToInt64M.ISizeToInt32ToInt64_checked"
# Lean's own proofs, generated by lerefl.py, so that the import needs no extra flag: each use that reaches an
# inductive the
# import declares with a flag outside compose/trusted-assumptions.txt replaced by a checked term (rules
# le_refl, punit and copy of lerefl.py; rerun: python3 audit/bridge/roots/lerefl.py EXPORT --lean-v
# $LEAN_IMPORT/src/Lean.v --with A for each A of the other lists $lerefl, EXPORT the closure of run.sh
# check; run.sh check runs it with --check): the three BitVec theorems (the simp step `n <= n` at
# Nat.instIsLinearOrder, Lean 4.35's seven Std order classes) and chunkSize_eq_sizeOf_of_accessMode
# (Memory/Basic.lean:1163, `cases` on Clight.CType: PUnit.{0}, definitional UIP), through which
# AutomaticArrayElementOffsetToInt.v's imported theorems sizeOf_positive_of_accessMode and
# sizeOf_le_eight_of_accessMode reached PUnit.  One statement, one file: two theorems of
# one statement name one FILE:CHECKED (Recording.runtime._proof_1 and LP64ClightContext.context._proof_1,
# `IntegerModel.Valid (TargetModel.integers lp64) /\ (pointerBits lp64 = 32 \/ pointerBits lp64 = 64)`:
# TargetValidLp64.v, one lemma registered for both; lerefl.py refuses two files of one statement)
lerefl="BitVec.setWidth_eq=SetWidthEq.v:SetWidthEq_checked
  BitVec.extractLsb'_append_eq_left=ExtractLsbAppendLeft.v:ExtractLsbAppendLeft_checked
  BitVec.extractLsb'_append_eq_right=ExtractLsbAppendRight.v:ExtractLsbAppendRight_checked
  LeanCodegen.CompCert.V318.Concrete.chunkSize_eq_sizeOf_of_accessMode=ChunkSizeEqSizeOf.v:ChunkSizeEqSizeOf_checked
  String.Pos.Raw.le_refl=PosRawLeRefl.v:PosRawLeRefl_checked
  Nat.min_self=NatMinSelf.v:NatMinSelf_checked
  LeanCodegen.EndToEnd.Recording.runtime._proof_1=TargetValidLp64.v:TargetValidLp64_checked
  LeanCodegen.EmitC.LP64ClightContext.context._proof_1=TargetValidLp64.v:TargetValidLp64_checked
  _private.LeanCodegen.EmitC.Surface.0.LeanCodegen.EmitC.Surface.Statement.renderCodeDeclarations_tail_size_le=RenderTailSizeLe.v:RenderTailSizeLe_checked
  BitVec.msb_eq_getLsbD_last=MsbEqGetLsbDLast.v:MsbEqGetLsbDLast_checked
  BitVec.getLsbD_last=GetLsbDLast.v:GetLsbDLast_checked
  BitVec.le_refl=BitVecLeRefl.v:BitVecLeRefl_checked
  BitVec.iunfoldr_replace._proof_1=IunfoldrReplaceProof1.v:IunfoldrReplaceProof1_checked"
T=LeanCodegen.EmitC.ToClight.
# $poly: the checked replacements of the _sparseCasesOn
# definitions over LeanCodegen.EmitC.Surface.CType, each gen_sparse.py's file at instance 0 and at
# instance 1 (the motive in SProp, NAME_inst1; the certify rows declare the 19 _sparseCasesOn of
# CType.structuralEq at instance 1 at their first use).  $poly is empty here:
# only poly_export sets it, from the export that is imported, so no file is bound to a _sparseCasesOn_<k>
# by its number <k>: Lean numbers the sparse matches of a function in the order it compiles them, so a
# change of the function renumbers them, and a file bound by number would name another handler.
# gen_sparse.py poly writes each replacement from the export itself.
# The four modules Surface, ToClight.Expr, ToClight.Ground and ToClight.Decl define 32
# _sparseCasesOn, 9 of them over CType, and lp64Header_eq's closure none over CType.
poly=""
# poly_export EXPORT OUTDIR [DECLARED]: gen_sparse.py poly
# writes into OUTDIR the replacement of every _sparseCasesOn over CType that EXPORT defines (only those
# named in the file DECLARED, if given), from the handlers and the mask that EXPORT gives it (its type's
# binders and its else premise), and $poly is set to its NAME=Sparse_<name>.v:Sparse_<name> pairs.
# roots_pairs then loads them in the "@alone=RootBits.v+RootNat.v+RootEq.v" group.  The import
# checks each file against the exported definition (type and body convertible) in Error Mode Fail, so a
# file that does not match fails there.  Its summary line ("gen_sparse poly: N replacements ...") and
# every "refused: NAME: reason" line go to stderr; a refused definition keeps Lean's term.  The callers:
# ../box/run.sh (prep_row), ../compose/run.sh (ROOTS_AUTO), ../compose/import_tail.sh and run.sh
# here.
poly_export() {
  if [ -n "${3:-}" ]; then
    pe_new=$(python3 audit/bridge/roots/gen_sparse.py poly "$1" "$2" --declared "$3") || return 1
  else
    pe_new=$(python3 audit/bridge/roots/gen_sparse.py poly "$1" "$2") || return 1
  fi
  poly=$pe_new
}
int="${M}_proof_1_15=AlignedProof15.v:AlignedProof15_checked
  ${M}_proof_1_16=AlignedProof16.v:AlignedProof16_checked
  ${M}_proof_1_17=AlignedProof17.v:AlignedProof17_checked
  LeanCodegen.CompCert.V318.Concrete.Memory.aligned_eq_false_of_modulus_lt=AlignedEqFalse.v:AlignedEqFalse_checked
  LeanCodegen.CompCert.V318.Concrete.Memory.natOfBytes_bytesOfUInt64=NatOfBytesBytesOfUInt64.v:NatOfBytesBytesOfUInt64_checked"
# The fourteen omega lemmas of LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar,
# one file (CodesGoUtf8EncodeChar.v, with the lemmas of RootNat.v), loaded once before the first of them
# ("@alone" group in roots_pairs): Lean's proofs check omega certificates over Int literals such as
# 55296, 1114112 and 262144, on which the import overflows the stack
# And the theorem itself (CodesGoUtf8EncodeChar_checked, the same file): the
# import of its Lean proof runs over the 120 s Line Timeout
go="LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar._proof_1_1=-:CodesGoUtf8EncodeChar1_checked
  LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar._proof_1_7=-:CodesGoUtf8EncodeChar7_checked
  LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar._proof_1_8=-:CodesGoUtf8EncodeChar8_checked
  LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar._proof_1_9=-:CodesGoUtf8EncodeChar9_checked
  LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar._proof_1_10=-:CodesGoUtf8EncodeChar10_checked
  LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar._proof_1_11=-:CodesGoUtf8EncodeChar11_checked
  LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar._proof_1_12=-:CodesGoUtf8EncodeChar12_checked
  LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar._proof_1_13=-:CodesGoUtf8EncodeChar13_checked
  LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar._proof_1_14=-:CodesGoUtf8EncodeChar14_checked
  LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar._proof_1_15=-:CodesGoUtf8EncodeChar15_checked
  LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar._proof_1_16=-:CodesGoUtf8EncodeChar16_checked
  LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar._proof_1_17=-:CodesGoUtf8EncodeChar17_checked
  LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar._proof_1_18=-:CodesGoUtf8EncodeChar18_checked
  LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar._proof_1_19=-:CodesGoUtf8EncodeChar19_checked
  LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar=-:CodesGoUtf8EncodeChar_checked"
# Eighteen omega side conditions of check_sound's closure, bounds on a natural number
# against 2 ^ 31, 2 ^ 32, 2 ^ 63, 2 ^ 64 or such literals that contradict each other (for all x, bounds, False),
# one file (PowBounds.v: no power or literal is computed; generated from the exported types), loaded once
# ("@alone" group in roots_pairs, after RootNat.v) before the first of them: Lean's proofs check omega
# certificates over Int literals of 2 ^ 32 and more, whose import runs over the 120 s Line Timeout; the
# eighteen are every theorem of the closure from the first of them on whose value uses Lean.Omega and a
# literal of 2 ^ 32 or more.  Two of them (clight1BoxedScalarLetAssignmentOutcome._proof_1_1 and
# Clight1Literal.unsignedLessEqual_smallNatLimitWord._proof_1_4) are no longer in the closure; their roots
# are kept, unregistered, in PowBounds.v's Module PowBoundsUnregistered.  Twelve of the other sixteen are here,
# the other four under their new numbers in $powrenum below
pow="LeanCodegen.CompCert.V318.Concrete.Word32.toLong_signed_ofNat._proof_1_4=-:ToLongSignedOfNatProof14_checked
  LeanCodegen.CompCert.V318.Concrete.Word32.toLong_signed_ofNat._proof_1_6=-:ToLongSignedOfNatProof16_checked
  LeanCodegen.CompCert.V318.Concrete.Runtime.boxTaggedWord_ofNat._proof_1_1=-:BoxTaggedWordOfNatProof11_checked
  LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.widenedUInt32_toNat._proof_1_1=-:WidenedUInt32ToNatProof11_checked
  LeanCodegen.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.naturalLetSimulation._proof_1_1=-:NaturalLetSimulationProof11_checked
  LeanCodegen.CompCert.V318.Concrete.Runtime.clight1NaturalLetExecution._proof_1_1=-:Clight1NaturalLetExecutionProof11_checked
  LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.widenedUInt32_toNat_lt._proof_1_1=-:WidenedUInt32ToNatLtProof11_checked
  LeanCodegen.CompCert.V318.Concrete.Runtime.clight1NaturalAssignmentOutcome._proof_1_1=-:Clight1NaturalAssignmentOutcomeProof11_checked
  LeanCodegen.CompCert.V318.Concrete.Laws.scalarLiteralCasts._proof_1_1=-:ScalarLiteralCastsProof11_checked
  LeanCodegen.CompCert.V318.Concrete.Laws.scalarLiteralCasts._proof_1_5=-:ScalarLiteralCastsProof15_checked
  LeanCodegen.CompCert.V318.Concrete.Laws.scalarLiteralCasts._proof_1_6=-:ScalarLiteralCastsProof16_checked
  LeanCodegen.EmitC.RuntimeRefinement.emittedNatLiteralSupported_lp64_lt._proof_1_1=-:EmittedNatLiteralSupportedLp64LtProof11_checked"
# The other four of the sixteen, under the numbers Lean gives them now (Lean numbers the auxiliary theorems
# of Laws.lean in order, so a change before them renumbers them); each type is the earlier one with its
# binder names and infos erased.  PowBoundsRenumbered.v registers PowBounds.v's four definitions, unchanged,
# for the new names (PowBounds.v keeps its text), loaded once ("@alone" group in roots_pairs, after RootNat.v
# and PowBounds.v) before the first of them.  The closure declares none of the four now: they are in $gone
# below
powrenum="_private.LeanCodegen.Simulation.Concrete.Laws.0.LeanCodegen.CompCert.V318.Concrete.Laws.CaseOperators.equal_uint32_int._proof_1_14=-:EqualUint32IntProof1167_checked
  _private.LeanCodegen.Simulation.Concrete.Laws.0.LeanCodegen.CompCert.V318.Concrete.Laws.CaseOperators.equal_uint32_long._proof_1_5=-:EqualUint32LongProof1168_checked
  LeanCodegen.CompCert.V318.Concrete.Laws.CaseOperators.laws._proof_1_5=-:LawsProof1168_checked
  LeanCodegen.CompCert.V318.Concrete.Laws.CaseOperators.laws._proof_1_6=-:LawsProof1169_checked"
# the other replacements of the bridge (../rocq, ../uint, ../lcnf), used where the closure has the constant
# (NAME=FILE:CHECKED where the registered constant is not NAME with "_" for "." and "_checked")
bridge="Char.ofNatAux=CharOfNatAux.v Nat.Internal.Linear.ExprCnstr.denote_toNormPoly=DenoteToNormPoly.v:denote_toNormPoly_checked
  Nat.mul_add_div._f=MulAddDiv.v:mul_add_div_f_checked
  LeanCodegen.RuntimeLimits.lean64._proof_1=RuntimeLimitsLean64.v:lean64_proof_1_checked
  LeanCodegen.EmitC.ToClight.addDeclaredLocal_preservesLocal=AddDeclaredLocalPreservesLocal.v
  LeanCodegen.EmitC.ToClight.addDeclaredLocal_preservesVariable=AddDeclaredLocalPreservesVariable.v"
# ../uint/UIntBounds.v holds the replacement of UInt32.ofNatLT and the module UIntBounds, which these
# use; it is loaded once (@first), just before the first of the replacements named after it, since
# UInt32.toFin, which UInt32.toNat_lt needs, can come before UInt32.ofNatLT in the export.  The files are
# Lean core lemmas of check_sound's closure whose import runs over the 120 s Line Timeout or overflows the
# stack (Lean's proofs pass or decide bounds stated with 2 ^ 32 or 2 ^ 64, or with USize.size, at the
# literals): UInt32ToNatModUInt64Size.v, UInt64OfNatUInt32ToNat.v, UInt32ToNatOfNatOfLtPrime.v,
# UInt64ToNatOfNatOfLtPrime.v, UInt32OfNatUInt8ToNat.v, TaggedWordToNatOfNat.v, UInt32OfNatUInt16ToNat.v and
# WidenedUInt32ToNat.v, and the ten core lemmas UInt64ToNatModSize.v, USizeToNatModUInt64Size.v,
# UInt32ToNatOfNatLT.v, UInt64ToNatOfNatLT.v, UInt32ToFinToUInt64.v, USizeSizeLeUInt64Size.v,
# USizeSizeDvdUInt64Size.v, UInt32SizeDvdUSizeSize.v, UInt32ToUInt8OfNat.v and UInt32ToUInt16OfNat.v, each
# Lean's proof with the power rewritten to doublings (UIntBounds.v), System.Platform.numBits_eq's two cases
# for USize.size and Nat.pow_dvd_pow for the divisibility facts
uint="USize.size_eq=USizeSizeEq.v USize.le_size=USizeLeSize.v
  UInt64.toFin=UInt64ToFin.v USize.size_le=USizeSizeLe.v USize.ofNat32._proof_1=USizeOfNat32.v
  UInt64.toNat_lt=UInt64ToNatLt.v UInt32.toNat_shiftLeft=UInt32ToNatShiftLeft.v
  UInt64.ofNatLT=UInt64OfNatLT.v UInt32.toUInt64._proof_1=UInt32ToUInt64.v
  UInt32.toFin=UInt32ToFin.v UInt32.toNat_lt_size=UInt32ToNatLtSize.v UInt64.toNat_lt_size=UInt64ToNatLtSize.v
  UInt32.toNat_mod_uInt64Size=UInt32ToNatModUInt64Size.v UInt64.ofNat_uInt32ToNat=UInt64OfNatUInt32ToNat.v
  UInt32.toNat_ofNat_of_lt'=UInt32ToNatOfNatOfLtPrime.v UInt64.toNat_ofNat_of_lt'=UInt64ToNatOfNatOfLtPrime.v
  UInt32.ofNat_uInt8ToNat=UInt32OfNatUInt8ToNat.v UInt32.ofNat_uInt16ToNat=UInt32OfNatUInt16ToNat.v
  LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.widenedUInt32_toNat=WidenedUInt32ToNat.v:WidenedUInt32ToNat_checked
  _private.LeanCodegen.Simulation.Concrete.Let.Nat.0.LeanCodegen.CompCert.V318.Concrete.Runtime.taggedWord_toNat_ofNat=TaggedWordToNatOfNat.v:TaggedWordToNatOfNat_checked
  UInt64.toNat_mod_size=UInt64ToNatModSize.v USize.toNat_mod_uInt64Size=USizeToNatModUInt64Size.v
  UInt32.toNat_ofNatLT=UInt32ToNatOfNatLT.v UInt64.toNat_ofNatLT=UInt64ToNatOfNatLT.v
  UInt32.toFin_toUInt64._proof_1=UInt32ToFinToUInt64.v USize.size_le_uint64Size=USizeSizeLeUInt64Size.v
  USize.size_dvd_uInt64Size=USizeSizeDvdUInt64Size.v UInt32.size_dvd_usizeSize=UInt32SizeDvdUSizeSize.v
  UInt32.toUInt8_ofNat'=UInt32ToUInt8OfNat.v UInt32.toUInt16_ofNat'=UInt32ToUInt16OfNat.v"

# The UIntN.ofBitVec shifts by UIntN.ofNat b of check_sound's closure,
# whose Lean proofs (simp [Nat.mod_eq_of_lt hb]) convert N % 2 ^ N; one lemma for every width,
# ShiftAmount.mod_width ((b % 2 ^ w) % (w % 2 ^ w) = b for b < w), loaded once ("@alone" group in roots_pairs,
# after RootNat.v) before the first of them
shift="UInt64.ofBitVec_shiftRight=UInt64OfBitVecShiftRight.v:UInt64OfBitVecShiftRight_checked
  UInt32.ofBitVec_shiftRight=UInt32OfBitVecShiftRight.v:UInt32OfBitVecShiftRight_checked
  UInt32.ofBitVec_shiftLeft=UInt32OfBitVecShiftLeft.v:UInt32OfBitVecShiftLeft_checked"
# The 31 checked replacements for the order-family classes (the unsafe-hierarchy import flags of Std.Refl
# .. Std.IsLinearOrder, Std.Associative, Std.LawfulOrderLT@1 and LawfulMonad/LawfulApplicative/LawfulFunctor@3,
# which compose/trusted-assumptions.txt does not list): most by lerefl.py's le_refl substitutions and its and
# rule, three by hand, each over Lean's statement with every argument quantified; the import uses one only
# where it finds it convertible with Lean's constant, and then imports no proof of Lean that reaches those
# flags.  The last two are LeanCodegen's computes_of_execStmt? and computes_log2, refused: their flags are
# those of six Prop structures (FunctionEntry1MemoryLaws, ByValueLocalStoreAvailable, AssignmentSeparation,
# ByValueAssignmentLaws, LocalAllocationInvariant, LocalBlockInvariant) and their constructors, which the and
# rule prints as the nested And of their fields, with no Lean change; each keeps the S-class flags that it
# reaches (State.AgreesAt and State.PreservesExistingBlocks with their _mk, PUnit_inst1), which the strict
# check still refuses.  Each FILE is an "@alone" group of its own (it names only constants of its NAME's
# closure) with the DEPs of $flaggeddep, the files whose names its proofs use (none for the last two, which
# name other lists' CHECKED only): four of the UTF-8 lemmas use Utf8DecodeCharEqExtract_checked, two of them
# LeSizeOfUtf8DecodeCharEqSome_checked too, PosRawIsValidUTF8ExtractIff.v uses
# PosRawIsValidIffIsUTF8FirstByte_checked, and RenderMapMRender.v and LowerExternalMemOfMapM.v use
# ListMapMConsExcept.v (List.mapM_cons at Except without LawfulMonad; no NAME, no Register).  roots/run.sh
# check exports none of them (its export is the closure of the left sides of the lists it names):
# their Rocq checks are the runs over a Box chain, one file per run, and every chain or compose
# import that declares them.  What those runs show: for every file the conversion with Lean's
# theorem passes, ../box/assumptions.sh fails on Lean's own proof, and the audit of the replacement adds no
# unlisted assumption.  That is a subset check, not strict acceptance: the audit is clean (0 unlisted) for 17
# of the first 29 files and for ListMapMConsExcept.v, but 12 of the 29 keep unlisted assumptions that they
# reach through other constants of the chain (StringJoinCons.v 6 of 8, ExternPatternAuxProof3.v 24 of 26, the
# nine UTF-8 lemmas all 20 or 22, RenderMapMRender.v all 27), and so do the last two (5 of 17 and 19 of 31).
# Strict acceptance of these roots stays open until a fresh import that declares every file of $flagged audits
# them clean.
flagged="List.foldl_eq_foldlM=ListFoldlEqFoldlM.v:ListFoldlEqFoldlM_checked
  Array.getElem_push_eq=ArrayGetElemPushEq.v:ArrayGetElemPushEq_checked
  List.take_eq_take_min=ListTakeEqTakeMin.v:ListTakeEqTakeMin_checked
  BitVec.le_zero_iff=BitVecLeZeroIff.v:BitVecLeZeroIff_checked
  UInt8.le_refl=UInt8LeRefl.v:UInt8LeRefl_checked
  UInt16.le_refl=UInt16LeRefl.v:UInt16LeRefl_checked
  UInt32.le_refl=UInt32LeRefl.v:UInt32LeRefl_checked
  UInt64.le_refl=UInt64LeRefl.v:UInt64LeRefl_checked
  USize.le_refl=USizeLeRefl.v:USizeLeRefl_checked
  String.join_cons=StringJoinCons.v:StringJoinCons_checked
  _private.Lean.Compiler.ExternAttr.0.Lean.expandExternPatternAux._unary._proof_3=ExternPatternAuxProof3.v:ExternPatternAuxProof3_checked
  BitVec.carry_zero=BitVecCarryZero.v:BitVecCarryZero_checked
  BitVec.msb_intMin=BitVecMsbIntMin.v:BitVecMsbIntMin_checked
  BitVec.msb_signExtend=BitVecMsbSignExtend.v:BitVecMsbSignExtend_checked
  BitVec.toNat_ge_of_msb_true=BitVecToNatGeOfMsbTrue.v:BitVecToNatGeOfMsbTrue_checked
  ISize.toInt_toInt64=ISizeToIntToInt64.v:ISizeToIntToInt64_checked
  Int32.toInt_toISize=Int32ToIntToISize.v:Int32ToIntToISize_checked
  Int64.toInt_toISize=Int64ToIntToISize.v:Int64ToIntToISize_checked
  ByteArray.extract_zero_size=ByteArrayExtractZeroSize.v:ByteArrayExtractZeroSize_checked
  ByteArray.extract_append_eq_left=ByteArrayExtractAppendEqLeft.v:ByteArrayExtractAppendEqLeft_checked
  String.Pos.Raw.isValid_iff_isUTF8FirstByte=PosRawIsValidIffIsUTF8FirstByte.v:PosRawIsValidIffIsUTF8FirstByte_checked
  String.Pos.Raw.isValidUTF8_extract_iff=PosRawIsValidUTF8ExtractIff.v:PosRawIsValidUTF8ExtractIff_checked
  ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract=Utf8DecodeCharEqExtract.v:Utf8DecodeCharEqExtract_checked
  ByteArray.le_size_of_utf8DecodeChar?_eq_some=LeSizeOfUtf8DecodeCharEqSome.v:LeSizeOfUtf8DecodeCharEqSome_checked
  ByteArray.isUTF8FirstByte_of_isSome_utf8DecodeChar?=IsUTF8FirstByteOfIsSomeUtf8DecodeChar.v:IsUTF8FirstByteOfIsSomeUtf8DecodeChar_checked
  _private.Init.Data.String.Basic.0.ByteArray.isSome_utf8Decode?go_iff=IsSomeUtf8DecodeGoIff.v:IsSomeUtf8DecodeGoIff_checked
  ByteArray.utf8Decode?_utf8Encode_singleton_append=Utf8DecodeUtf8EncodeSingletonAppend.v:Utf8DecodeUtf8EncodeSingletonAppend_checked
  LeanCodegen.EndToEnd.EntryCheck.Render.mapM_render=RenderMapMRender.v:RenderMapMRender_checked
  LeanCodegen.EmitC.RuntimeHeaderClight.lowerExternal_mem_of_mapM=LowerExternalMemOfMapM.v:LowerExternalMemOfMapM_checked
  LeanCodegen.Runtime.Header.Inline.computes_of_execStmt?=InlineComputesOfExecStmt.v:InlineComputesOfExecStmt_checked
  LeanCodegen.Tactic.Header.UIntType.computes_log2=UIntTypeComputesLog2.v:UIntTypeComputesLog2_checked"
# FILE=DEP+DEP...: the files of $flagged (or ListMapMConsExcept.v) whose names FILE uses, every one (split.py loads only
# the DEPs named in a group, not theirs), in the order of $flagged
flaggeddep="LeSizeOfUtf8DecodeCharEqSome.v=Utf8DecodeCharEqExtract.v
  IsUTF8FirstByteOfIsSomeUtf8DecodeChar.v=Utf8DecodeCharEqExtract.v
  IsSomeUtf8DecodeGoIff.v=Utf8DecodeCharEqExtract.v+LeSizeOfUtf8DecodeCharEqSome.v
  Utf8DecodeUtf8EncodeSingletonAppend.v=Utf8DecodeCharEqExtract.v+LeSizeOfUtf8DecodeCharEqSome.v
  PosRawIsValidUTF8ExtractIff.v=PosRawIsValidIffIsUTF8FirstByte.v
  RenderMapMRender.v=ListMapMConsExcept.v
  LowerExternalMemOfMapM.v=ListMapMConsExcept.v"
# The NAMEs of the lists above that check_sound's closure no longer declares.  The lists keep them with their
# files (a file taken out of the lists is a deletion of its statements under the .v STATEMENT GATE), so an
# export that declares one still gets its replacement; roots_pairs with ROOTS_CLOSURE accepts them, and only
# them, as not declared, and fails when one of them is declared again.  UInt32.ofNat_add,
# UInt32.ofNat_eq_iff_mod_eq_toNat and UInt32.ofNat_mul: their files UInt32OfNatAdd.v,
# UInt32OfNatEqIffModEqToNat.v and UInt32OfNatMul.v stay in the lists above.  The four NAMEs of $powrenum,
# whose auxiliary theorems a proof change of Laws.lean takes out of the closure (the four fit widenings by
# Nat.lt_of_lt_of_le and Nat.pow_le_pow_right, no omega); $powrenum and PowBoundsRenumbered.v stay as they are
# uses: Lean names that a replacement file cites but that no left side of the lists above reaches, so that
# roots/run.sh check exports them too (its export is the closure of the left sides only):
# ISizeToIntBmodTwoPowNumBits.v's proof is BitVec.toInt_bmod_cancel, which that export lacks otherwise;
# $uses goes FIRST in the export list, so that its closure precedes every Load (split.py places a Load after
# its own left side only)
uses="BitVec.toInt_bmod_cancel Nat.or_comm Nat.pow_lt_pow_right"
gone="UInt64.toUInt32_toUInt8 UInt64.toUInt32_toUInt16 USize.toUInt32_toUInt8 USize.toUInt32_toUInt16
  USize.toUInt32_toUInt64 UInt32.size_le_usizeSize BitVec.le_refl
  LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal.widenedUInt32_toNat_lt._proof_1_1
  UInt32.toFin_toUInt64._proof_1 UInt64.ofBitVec_shiftRight UInt32.ofBitVec_shiftRight
  UInt32.ofNat_add UInt32.ofNat_eq_iff_mod_eq_toNat UInt32.ofNat_mul
  _private.LeanCodegen.Simulation.Concrete.Laws.0.LeanCodegen.CompCert.V318.Concrete.Laws.CaseOperators.equal_uint32_int._proof_1_14
  _private.LeanCodegen.Simulation.Concrete.Laws.0.LeanCodegen.CompCert.V318.Concrete.Laws.CaseOperators.equal_uint32_long._proof_1_5
  LeanCodegen.CompCert.V318.Concrete.Laws.CaseOperators.laws._proof_1_5
  LeanCodegen.CompCert.V318.Concrete.Laws.CaseOperators.laws._proof_1_6"
# roots_pairs: $pairs (the NAME=FILE arguments of split.py for the declared replacements, in the
# order of the groups above) and $bound (the file after which the 30 s Line Timeout starts).  A FILE of
# $plain or $lerefl that serves several NAMEs (one statement, one file) is one "@alone=FILE"
# group of NAME=-:CHECKED pairs, so split.py loads it once, before the first of its declared NAMEs.
# RootEq.v (the equality lemmas tr, sym, trans, to_eq, of_eq, nat_eq, nat_inj and of_nat,
# which 45 files of this directory had as 70 local copies) names only Lean.v, so it is the first "@first"
# file, loaded before the first replacement of any export, and a DEP of each "@alone" group whose files
# name it (RootEnc.v, RootDec.v, RootBits.v, CodesGoUtf8EncodeChar.v).
roots_pairs() {
  pairs=" @first=RootEq.v"
  for a in $bridge; do has "${a%%=*}" && pairs="$pairs $a"; done
  u=""
  for a in $uint; do has "${a%%=*}" && u="$u $a"; done
  has UInt32.ofNatLT && u="$u UInt32.ofNatLT=-:UInt32_ofNatLT_checked"
  [ -n "$u" ] && pairs="$pairs @first=UIntBounds.v$u"
  rp_shared=$(for a in $plain $lerefl; do rp_f=${a#*=}; echo "${rp_f%%:*}"; done | sort | uniq -d)
  for a in $plain $lerefl; do
    rp_f=${a#*=}
    [ -n "$rp_shared" ] && echo "$rp_shared" | grep -qxF "${rp_f%%:*}" && continue
    has "${a%%=*}" && pairs="$pairs $a"
  done
  for rp_g in $rp_shared; do
    u=""
    for a in $plain $lerefl; do
      rp_f=${a#*=}
      rp_c=""
      case $rp_f in *:*) rp_c=:${rp_f#*:} ;; esac
      [ "${rp_f%%:*}" = "$rp_g" ] && has "${a%%=*}" && u="$u ${a%%=*}=-$rp_c"
    done
    [ -n "$u" ] && pairs="$pairs @alone=$rp_g$u"
  done
  pairs="$pairs @first=RootNat.v"
  for a in $nat; do has "${a%%=*}" && pairs="$pairs $a"; done
  e=""
  for a in $enc; do has "${a%%=*}" && e="$e $a"; done
  u=""
  for a in $u32; do has "${a%%=*}" && u="$u $a"; done
  [ -n "$u" ] && pairs="$pairs @first=RootU32.v$u"
  u=""
  for a in $utf8; do has "${a%%=*}" && u="$u $a"; done
  [ -n "$u" ] && pairs="$pairs @first=RootUtf8.v$u"
  [ -n "$e" ] && pairs="$pairs @alone=RootEnc.v+RootNat.v+RootEq.v$e"
  u=""
  for a in $dec; do has "${a%%=*}" && u="$u $a"; done
  [ -n "$u" ] && pairs="$pairs @alone=RootDec.v+RootEq.v$u"
  pairs="$pairs @first=RootInt.v"
  for a in $int; do has "${a%%=*}" && pairs="$pairs $a"; done
  u=""
  for a in $poly; do has "${a%%=*}" && u="$u $a"; done
  [ -n "$u" ] && pairs="$pairs @alone=RootBits.v+RootNat.v+RootEq.v$u"
  u=""
  for a in $go; do has "${a%%=*}" && u="$u $a"; done
  [ -n "$u" ] && pairs="$pairs @alone=CodesGoUtf8EncodeChar.v+RootNat.v+RootEq.v$u"
  u=""
  for a in $pow; do has "${a%%=*}" && u="$u $a"; done
  rp_r=""
  for a in $powrenum; do has "${a%%=*}" && rp_r="$rp_r $a"; done
  # PowBoundsRenumbered.v needs PowBounds.v's definitions: the "@alone" group of PowBounds.v comes first, with no
  # NAME when the export declares none of $pow
  [ -n "$u$rp_r" ] && pairs="$pairs @alone=PowBounds.v+RootNat.v$u"
  [ -n "$rp_r" ] && pairs="$pairs @alone=PowBoundsRenumbered.v+RootNat.v+PowBounds.v$rp_r"
  u=""
  for a in $shift; do has "${a%%=*}" && u="$u $a"; done
  [ -n "$u" ] && pairs="$pairs @alone=ShiftAmount.v+RootNat.v$u"
  # One "@alone" group per FILE of $flagged that the export declares, FILE+DEPs of
  # $flaggeddep (each DEP an earlier group); a FILE with a DEP of $flagged that has no group (its NAME not declared) gets
  # none (the import keeps Lean's proof of its NAME); before the first FILE that needs it, the group of
  # ListMapMConsExcept.v alone (no NAME)
  rp_m="" rp_done=" "
  for a in $flagged; do
    has "${a%%=*}" || continue
    rp_f=${a#*=}; rp_c=${rp_f#*:}; rp_f=${rp_f%%:*}
    rp_d="" rp_ok=1
    for b in $flaggeddep; do [ "${b%%=*}" = "$rp_f" ] && rp_d=${b#*=}; done
    for b in $(echo "$rp_d" | tr '+' ' '); do
      case $b in
        ListMapMConsExcept.v) ;;
        *) case $rp_done in *" $b "*) ;; *) rp_ok="" ;; esac ;;
      esac
    done
    [ -n "$rp_ok" ] || continue
    case "+$rp_d+" in
      *+ListMapMConsExcept.v+*) [ -n "$rp_m" ] || { pairs="$pairs @alone=ListMapMConsExcept.v"; rp_m=1; } ;;
    esac
    pairs="$pairs @alone=$rp_f${rp_d:++$rp_d} ${a%%=*}=-:$rp_c"
    rp_done="$rp_done$rp_f "
  done
  # The pairs of lerefl.py --auto (../compose/run.sh, ROOTS_AUTO), one line each
  # (NAME=FILE:CHECKED, or an "@alone=FILE NAME=-:CHECKED..." group), a line only if it declares all its
  # NAMEs; split.py gives a NAME the "@first" files named before it and an "@alone" group the NAMEs after
  # it, so the NAME=FILE:CHECKED lines go first (no "@first" file) and the groups last
  if [ -n "${ROOTS_AUTO_PAIRS:-}" ]; then
    rp_front="" rp_back=""
    while read -r rp_l; do
      rp_ok=1
      for a in $rp_l; do case $a in @*) ;; *) has "${a%%=*}" || rp_ok=0 ;; esac; done
      [ "$rp_ok" = 1 ] || continue
      case $rp_l in @*) rp_back="$rp_back $rp_l" ;; *) rp_front="$rp_front $rp_l" ;; esac
    done < "$ROOTS_AUTO_PAIRS"
    pairs="$rp_front$pairs$rp_back"
  fi
  bound=CharOfNatAux.v
  has Char.ofNatAux || bound=-
  # roots_pairs keeps a NAME only where "has" holds, so a
  # renamed constant (a renumbered auxiliary theorem) drops its replacement silently and the import meets
  # Lean's slow proof instead.  With ROOTS_CLOSURE=FILE (the declared names of the export that
  # every list is made for, check_sound's closure, one per line: ../scripts/ndjson_names.py's third column) it
  # fails closed: rc 1 and a "roots_pairs: ROOTS_CLOSURE ..." line on stderr when a NAME of a list is not in FILE,
  # unless $gone names it; and when a NAME of $gone is in FILE again or is in no list (a stale record).  The rows,
  # tests and composes (other exports, which declare only some names) do not set it: unchanged.
  if [ -n "${ROOTS_CLOSURE:-}" ]; then
    [ -s "$ROOTS_CLOSURE" ] || { echo "roots_pairs: ROOTS_CLOSURE $ROOTS_CLOSURE: no such file or empty" >&2; return 1; }
    rp_t=$(mktemp) || return 1
    for a in $bridge $uint $plain $lerefl $nat $enc $u32 $utf8 $dec $int $poly $go $pow $powrenum $shift $flagged; do echo "${a%%=*}"; done | sort -u > "$rp_t.all"
    for a in $gone; do echo "$a"; done | sort -u > "$rp_t.gone"
    rp_miss=$(grep -vxF -f "$ROOTS_CLOSURE" "$rp_t.all" | grep -vxF -f "$rp_t.gone" | tr '\n' ' ')
    rp_back=$(grep -xF -f "$ROOTS_CLOSURE" "$rp_t.gone" | tr '\n' ' ')
    rp_none=$(grep -vxF -f "$rp_t.all" "$rp_t.gone" | tr '\n' ' ')
    # `|| true`: grep -c exits 1 at a count of 0 (an empty $gone), which under the callers' set -e (compose/run.sh ->
    # import_tail.sh) would stop the shell with no message
    rp_na=$(wc -l < "$rp_t.all"); rp_ng=$(grep -c . "$rp_t.gone" || true)
    rm -f "$rp_t" "$rp_t.all" "$rp_t.gone"
    if [ -n "$rp_miss$rp_back$rp_none" ]; then
      [ -n "$rp_miss" ] && echo "roots_pairs: ROOTS_CLOSURE $ROOTS_CLOSURE: NAMEs of the lists not declared (renamed or gone: rename them in their list, or retire them in \$gone with a record): $rp_miss" >&2
      [ -n "$rp_back" ] && echo "roots_pairs: ROOTS_CLOSURE $ROOTS_CLOSURE: NAMEs of \$gone declared again (take them out of \$gone): $rp_back" >&2
      [ -n "$rp_none" ] && echo "roots_pairs: ROOTS_CLOSURE $ROOTS_CLOSURE: NAMEs of \$gone in no list: $rp_none" >&2
      return 1
    fi
    echo "roots_pairs: ROOTS_CLOSURE $ROOTS_CLOSURE: the $rp_na NAMEs of the lists are declared but the $rp_ng of \$gone" >&2
  fi
}
