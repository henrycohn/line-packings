module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28423 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28423_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28423Pattern row28423Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box28423_3_start : Option (Grid 12) := box28423_3_startRows.map Grid.ofRows
private theorem box28423_3_start_eq : (some (angleStart row28423Pattern row28423Cuts (207482242207841, 208221114021707))) = box28423_3_start := by decide +kernel

private def box28423_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_3_start.bind (run row28423Orientation.signs 31 0x6198862121806198b26386218290218061989276b28476928290428032809276a974769282907480a69786b36193b4838143a04390438043b05195314290))).map Grid.toRows)
private def box28423_3_gram0_run0 : Option (Grid 12) := box28423_3_gram0_run0Rows.map Grid.ofRows
private theorem box28423_3_gram0_run0_eq : (box28423_3_start.bind (run row28423Orientation.signs 31 0x6198862121806198b26386218290218061989276b28476928290428032809276a974769282907480a69786b36193b4838143a04390438043b05195314290)) = box28423_3_gram0_run0 := by decide +kernel

private theorem box28423_3_gram0_run : box28423_3_start.bind (run row28423Orientation.signs 31 0x6198862121806198b26386218290218061989276b28476928290428032809276a974769282907480a69786b36193b4838143a04390438043b05195314290) = box28423_3_gram0_run0 :=
  box28423_3_gram0_run0_eq

private def box28423_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_3_gram0_run0 0 0 10 11 (146775327831934) false).map Grid.toRows)
private def box28423_3_gram0_left : Option (Grid 12) := box28423_3_gram0_leftRows.map Grid.ofRows
private theorem box28423_3_gram0_left_eq : splitChild? row28423Orientation.signs box28423_3_gram0_run0 0 0 10 11 (146775327831934) false = box28423_3_gram0_left := by decide +kernel

private def box28423_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_3_gram0_run0 0 0 10 11 (146775327831934) true).map Grid.toRows)
private def box28423_3_gram0_right : Option (Grid 12) := box28423_3_gram0_rightRows.map Grid.ofRows
private theorem box28423_3_gram0_right_eq : splitChild? row28423Orientation.signs box28423_3_gram0_run0 0 0 10 11 (146775327831934) true = box28423_3_gram0_right := by decide +kernel

private def box28423_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_3_gram0_left.bind (run row28423Orientation.signs 10 0x5263526165b365a3b198b098a6b3a2b3b9a3ba53))).map Grid.toRows)
private def box28423_3_gram1_run0 : Option (Grid 12) := box28423_3_gram1_run0Rows.map Grid.ofRows
private theorem box28423_3_gram1_run0_eq : (box28423_3_gram0_left.bind (run row28423Orientation.signs 10 0x5263526165b365a3b198b098a6b3a2b3b9a3ba53)) = box28423_3_gram1_run0 := by decide +kernel

private theorem box28423_3_gram1_run : box28423_3_gram0_left.bind (run row28423Orientation.signs 10 0x5263526165b365a3b198b098a6b3a2b3b9a3ba53) = box28423_3_gram1_run0 :=
  box28423_3_gram1_run0_eq

private def box28423_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_3_gram1_run0 0 0 2 5 (-52202379368019) false).map Grid.toRows)
private def box28423_3_gram1_left : Option (Grid 12) := box28423_3_gram1_leftRows.map Grid.ofRows
private theorem box28423_3_gram1_left_eq : splitChild? row28423Orientation.signs box28423_3_gram1_run0 0 0 2 5 (-52202379368019) false = box28423_3_gram1_left := by decide +kernel

private def box28423_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_3_gram1_run0 0 0 2 5 (-52202379368019) true).map Grid.toRows)
private def box28423_3_gram1_right : Option (Grid 12) := box28423_3_gram1_rightRows.map Grid.ofRows
private theorem box28423_3_gram1_right_eq : splitChild? row28423Orientation.signs box28423_3_gram1_run0 0 0 2 5 (-52202379368019) true = box28423_3_gram1_right := by decide +kernel

private def box28423_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_3_gram1_left.bind (run row28423Orientation.signs 32 0x926565b395a365a352a3a692a6329281534154a032802180a940a34082a7a087a0b4a25354915091a841b4a08290a1903280a940a14095b882a792767692a07252a3a25370829281a84185418290328082a79276a0b4a194a97452a3a25376925491a841954154b0748092803280b450a140b09882a7a0877095a0b4a194a97452a3a2535091a84174803280b950b450a14095b8b49882a752a77095a0b4a194a974a2535091a841854195b054b075907480b950b450a14052a77095a0b4a194a094b053509195b07590a253b053509195b095b8b053b451854154215021))).map Grid.toRows)
private def box28423_3_gram2_run0 : Option (Grid 12) := box28423_3_gram2_run0Rows.map Grid.ofRows
private theorem box28423_3_gram2_run0_eq : (box28423_3_gram1_left.bind (run row28423Orientation.signs 32 0x926565b395a365a352a3a692a6329281534154a032802180a940a34082a7a087a0b4a25354915091a841b4a08290a1903280a940a14095b882a792767692a07252a3a25370829281a84185418290328082a79276a0b4a194a97452a3a25376925491a841954154b0748092803280b450a140b09882a7a0877095a0b4a194a97452a3a2535091a84174803280b950b450a14095b8b49882a752a77095a0b4a194a974a2535091a841854195b054b075907480b950b450a14052a77095a0b4a194a094b053509195b07590a253b053509195b095b8b053b451854154215021)) = box28423_3_gram2_run0 := by decide +kernel

private def box28423_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_3_gram2_run0.bind (run row28423Orientation.signs 32 0x926565b395a365a352a3a692a6329281534154a032802180a940a34082a7a087a0b4a25354915091a841b4a08290a1903280a940a14095b882a792767692a07252a3a25370829281a84185418290328082a79276a0b4a194a97452a3a25376925491a841954154b0748092803280b450a140b09882a7a0877095a0b4a194a97452a3a2535091a84174803280b950b450a14095b8b49882a752a77095a0b4))).map Grid.toRows)
private def box28423_3_gram2_run32 : Option (Grid 12) := box28423_3_gram2_run32Rows.map Grid.ofRows
private theorem box28423_3_gram2_run32_eq : (box28423_3_gram2_run0.bind (run row28423Orientation.signs 32 0x926565b395a365a352a3a692a6329281534154a032802180a940a34082a7a087a0b4a25354915091a841b4a08290a1903280a940a14095b882a792767692a07252a3a25370829281a84185418290328082a79276a0b4a194a97452a3a25376925491a841954154b0748092803280b450a140b09882a7a0877095a0b4a194a97452a3a2535091a84174803280b950b450a14095b8b49882a752a77095a0b4)) = box28423_3_gram2_run32 := by decide +kernel

private def box28423_3_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_3_gram2_run32.bind (run row28423Orientation.signs 32 0x926565b395a365a352a3a692a6329281534154a032802180a940a34082a7a087a0b4a25354915091a841b4a08290a1903280a940a14095b882a792767692a07252a3a25370829281a84185418290328082a79276a0b4a194a97452a3a253))).map Grid.toRows)
private def box28423_3_gram2_run64 : Option (Grid 12) := box28423_3_gram2_run64Rows.map Grid.ofRows
private theorem box28423_3_gram2_run64_eq : (box28423_3_gram2_run32.bind (run row28423Orientation.signs 32 0x926565b395a365a352a3a692a6329281534154a032802180a940a34082a7a087a0b4a25354915091a841b4a08290a1903280a940a14095b882a792767692a07252a3a25370829281a84185418290328082a79276a0b4a194a97452a3a253)) = box28423_3_gram2_run64 := by decide +kernel

private def box28423_3_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_3_gram2_run64.bind (run row28423Orientation.signs 15 0x926565b395a365a352a3a692a6329281534154a032802180a940a34082a7))).map Grid.toRows)
private def box28423_3_gram2_run96 : Option (Grid 12) := box28423_3_gram2_run96Rows.map Grid.ofRows
private theorem box28423_3_gram2_run96_eq : (box28423_3_gram2_run64.bind (run row28423Orientation.signs 15 0x926565b395a365a352a3a692a6329281534154a032802180a940a34082a7)) = box28423_3_gram2_run96 := by decide +kernel

private theorem box28423_3_gram2_run : box28423_3_gram1_left.bind (run row28423Orientation.signs 111 0x926565b395a365a352a3a692a6329281534154a032802180a940a34082a7a087a0b4a25354915091a841b4a08290a1903280a940a14095b882a792767692a07252a3a25370829281a84185418290328082a79276a0b4a194a97452a3a25376925491a841954154b0748092803280b450a140b09882a7a0877095a0b4a194a97452a3a2535091a84174803280b950b450a14095b8b49882a752a77095a0b4a194a974a2535091a841854195b054b075907480b950b450a14052a77095a0b4a194a094b053509195b07590a253b053509195b095b8b053b451854154215021) = box28423_3_gram2_run96 :=
  run_from_eq row28423Orientation.signs 32 79 0x926565b395a365a352a3a692a6329281534154a032802180a940a34082a7a087a0b4a25354915091a841b4a08290a1903280a940a14095b882a792767692a07252a3a25370829281a84185418290328082a79276a0b4a194a97452a3a25376925491a841954154b0748092803280b450a140b09882a7a0877095a0b4a194a97452a3a2535091a84174803280b950b450a14095b8b49882a752a77095a0b4a194a974a2535091a841854195b054b075907480b950b450a14052a77095a0b4a194a094b053509195b07590a253b053509195b095b8b053b451854154215021 box28423_3_gram2_run0_eq (run_from_eq row28423Orientation.signs 32 47 0x926565b395a365a352a3a692a6329281534154a032802180a940a34082a7a087a0b4a25354915091a841b4a08290a1903280a940a14095b882a792767692a07252a3a25370829281a84185418290328082a79276a0b4a194a97452a3a25376925491a841954154b0748092803280b450a140b09882a7a0877095a0b4a194a97452a3a2535091a84174803280b950b450a14095b8b49882a752a77095a0b4 box28423_3_gram2_run32_eq (run_from_eq row28423Orientation.signs 32 15 0x926565b395a365a352a3a692a6329281534154a032802180a940a34082a7a087a0b4a25354915091a841b4a08290a1903280a940a14095b882a792767692a07252a3a25370829281a84185418290328082a79276a0b4a194a97452a3a253 box28423_3_gram2_run64_eq (box28423_3_gram2_run96_eq)))

def box28423_3_gram2 : Tree 12 := .close 111 0x926565b395a365a352a3a692a6329281534154a032802180a940a34082a7a087a0b4a25354915091a841b4a08290a1903280a940a14095b882a792767692a07252a3a25370829281a84185418290328082a79276a0b4a194a97452a3a25376925491a841954154b0748092803280b450a140b09882a7a0877095a0b4a194a97452a3a2535091a84174803280b950b450a14095b8b49882a752a77095a0b4a194a974a2535091a841854195b054b075907480b950b450a14052a77095a0b4a194a094b053509195b07590a253b053509195b095b8b053b451854154215021
private theorem box28423_3_gram2_checked : box28423_3_gram2.checkToFrom row28423Orientation.signs (fun _ => false) box28423_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box28423_3_gram2_run (by decide +kernel)

private def box28423_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_3_gram1_right.bind (run row28423Orientation.signs 28 0xb09890b6b096b986609486b360b2b062869164916481b2818261b251219064b8b498b398b1986198b098b986615286916091926152616152))).map Grid.toRows)
private def box28423_3_gram3_run0 : Option (Grid 12) := box28423_3_gram3_run0Rows.map Grid.ofRows
private theorem box28423_3_gram3_run0_eq : (box28423_3_gram1_right.bind (run row28423Orientation.signs 28 0xb09890b6b096b986609486b360b2b062869164916481b2818261b251219064b8b498b398b1986198b098b986615286916091926152616152)) = box28423_3_gram3_run0 := by decide +kernel

private theorem box28423_3_gram3_run : box28423_3_gram1_right.bind (run row28423Orientation.signs 28 0xb09890b6b096b986609486b360b2b062869164916481b2818261b251219064b8b498b398b1986198b098b986615286916091926152616152) = box28423_3_gram3_run0 :=
  box28423_3_gram3_run0_eq

def box28423_3_gram3 : Tree 12 := .close 28 0xb09890b6b096b986609486b360b2b062869164916481b2818261b251219064b8b498b398b1986198b098b986615286916091926152616152
private theorem box28423_3_gram3_checked : box28423_3_gram3.checkToFrom row28423Orientation.signs (fun _ => false) box28423_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box28423_3_gram3_run (by decide +kernel)

def box28423_3_gram1 : Tree 12 := .split 10 0x5263526165b365a3b198b098a6b3a2b3b9a3ba53 2 5 (-52202379368019) box28423_3_gram2 box28423_3_gram3
private theorem box28423_3_gram1_checked : box28423_3_gram1.checkToFrom row28423Orientation.signs (fun _ => false) box28423_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box28423_3_gram1_run box28423_3_gram1_left_eq box28423_3_gram1_right_eq box28423_3_gram2_checked box28423_3_gram3_checked

private def box28423_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_3_gram0_right.bind (run row28423Orientation.signs 2 0xa5b3ba53))).map Grid.toRows)
private def box28423_3_gram4_run0 : Option (Grid 12) := box28423_3_gram4_run0Rows.map Grid.ofRows
private theorem box28423_3_gram4_run0_eq : (box28423_3_gram0_right.bind (run row28423Orientation.signs 2 0xa5b3ba53)) = box28423_3_gram4_run0 := by decide +kernel

private theorem box28423_3_gram4_run : box28423_3_gram0_right.bind (run row28423Orientation.signs 2 0xa5b3ba53) = box28423_3_gram4_run0 :=
  box28423_3_gram4_run0_eq

def box28423_3_gram4 : Tree 12 := .close 2 0xa5b3ba53
private theorem box28423_3_gram4_checked : box28423_3_gram4.checkToFrom row28423Orientation.signs (fun _ => false) box28423_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box28423_3_gram4_run (by decide +kernel)

def box28423_3_gram0 : Tree 12 := .split 31 0x6198862121806198b26386218290218061989276b28476928290428032809276a974769282907480a69786b36193b4838143a04390438043b05195314290 10 11 (146775327831934) box28423_3_gram1 box28423_3_gram4
private theorem box28423_3_gram0_checked : box28423_3_gram0.checkToFrom row28423Orientation.signs (fun _ => false) box28423_3_start = true :=
  Tree.checkToFrom_split_eq box28423_3_gram0_run box28423_3_gram0_left_eq box28423_3_gram0_right_eq box28423_3_gram1_checked box28423_3_gram4_checked

def box28423_3 : CoherenceTree 12 := .box box28423_3_gram0

theorem box28423_3_checked : box28423_3.withAngles row28423Pattern row28423Orientation.signs row28423Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28423Pattern) (s := row28423Orientation.signs) (cuts := row28423Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box28423_3_gram0)
    box28423_3_start_eq box28423_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
