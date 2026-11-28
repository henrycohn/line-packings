module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box11.Bounds

/-! # Gram checks for row 26376 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram22_right.bind (run row26376Orientation.signs 20 0xb16565b1b16565b1b16565b13210b16565b15041b16591b465b1b4615461a6b861b586b1ba81b261))).map Grid.toRows)
private def box26376_11_gram36_run0 : Option (Grid 12) := box26376_11_gram36_run0Rows.map Grid.ofRows
private theorem box26376_11_gram36_run0_eq : (box26376_11_gram22_right.bind (run row26376Orientation.signs 20 0xb16565b1b16565b1b16565b13210b16565b15041b16591b465b1b4615461a6b861b586b1ba81b261)) = box26376_11_gram36_run0 := by decide +kernel

private theorem box26376_11_gram36_run : box26376_11_gram22_right.bind (run row26376Orientation.signs 20 0xb16565b1b16565b1b16565b13210b16565b15041b16591b465b1b4615461a6b861b586b1ba81b261) = box26376_11_gram36_run0 :=
  box26376_11_gram36_run0_eq

private def box26376_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram36_run0 0 0 3 11 (-45144642465331) false).map Grid.toRows)
private def box26376_11_gram36_left : Option (Grid 12) := box26376_11_gram36_leftRows.map Grid.ofRows
private theorem box26376_11_gram36_left_eq : splitChild? row26376Orientation.signs box26376_11_gram36_run0 0 0 3 11 (-45144642465331) false = box26376_11_gram36_left := by decide +kernel

private def box26376_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram36_run0 0 0 3 11 (-45144642465331) true).map Grid.toRows)
private def box26376_11_gram36_right : Option (Grid 12) := box26376_11_gram36_rightRows.map Grid.ofRows
private theorem box26376_11_gram36_right_eq : splitChild? row26376Orientation.signs box26376_11_gram36_run0 0 0 3 11 (-45144642465331) true = box26376_11_gram36_right := by decide +kernel

private def box26376_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram36_left.bind (run row26376Orientation.signs 6 0x52612160a395a9b3a3b853b1))).map Grid.toRows)
private def box26376_11_gram37_run0 : Option (Grid 12) := box26376_11_gram37_run0Rows.map Grid.ofRows
private theorem box26376_11_gram37_run0_eq : (box26376_11_gram36_left.bind (run row26376Orientation.signs 6 0x52612160a395a9b3a3b853b1)) = box26376_11_gram37_run0 := by decide +kernel

private theorem box26376_11_gram37_run : box26376_11_gram36_left.bind (run row26376Orientation.signs 6 0x52612160a395a9b3a3b853b1) = box26376_11_gram37_run0 :=
  box26376_11_gram37_run0_eq

private def box26376_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram37_run0 0 0 3 11 (-54968978495448) false).map Grid.toRows)
private def box26376_11_gram37_left : Option (Grid 12) := box26376_11_gram37_leftRows.map Grid.ofRows
private theorem box26376_11_gram37_left_eq : splitChild? row26376Orientation.signs box26376_11_gram37_run0 0 0 3 11 (-54968978495448) false = box26376_11_gram37_left := by decide +kernel

private def box26376_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram37_run0 0 0 3 11 (-54968978495448) true).map Grid.toRows)
private def box26376_11_gram37_right : Option (Grid 12) := box26376_11_gram37_rightRows.map Grid.ofRows
private theorem box26376_11_gram37_right_eq : splitChild? row26376Orientation.signs box26376_11_gram37_run0 0 0 3 11 (-54968978495448) true = box26376_11_gram37_right := by decide +kernel

private def box26376_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram37_left.bind (run row26376Orientation.signs 32 0xa294a9b3a4b3a2b392b3ba83a492a392a972ba62b261a2614231a6212140213042103210a3b892a7a29742a621a6a6b5a1b5b9a593b4ba83ba539253a2615261a62132502130a4b9a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b392b35293ba83ba53526132502130a9b892a7a297b9a5a39593b498b35293ba833250a9b8a3b893b892a7a297b9a598a5a9b398b385b35293ba83ba538561526198412160325092a7a297b9a598a5a495a395a9b3ba83814350b16031a4b8a3b8a395a9b384b354b391b3ba83b953b04363b153b1b431))).map Grid.toRows)
private def box26376_11_gram38_run0 : Option (Grid 12) := box26376_11_gram38_run0Rows.map Grid.ofRows
private theorem box26376_11_gram38_run0_eq : (box26376_11_gram37_left.bind (run row26376Orientation.signs 32 0xa294a9b3a4b3a2b392b3ba83a492a392a972ba62b261a2614231a6212140213042103210a3b892a7a29742a621a6a6b5a1b5b9a593b4ba83ba539253a2615261a62132502130a4b9a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b392b35293ba83ba53526132502130a9b892a7a297b9a5a39593b498b35293ba833250a9b8a3b893b892a7a297b9a598a5a9b398b385b35293ba83ba538561526198412160325092a7a297b9a598a5a495a395a9b3ba83814350b16031a4b8a3b8a395a9b384b354b391b3ba83b953b04363b153b1b431)) = box26376_11_gram38_run0 := by decide +kernel

private def box26376_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram38_run0.bind (run row26376Orientation.signs 32 0xa294a9b3a4b3a2b392b3ba83a492a392a972ba62b261a2614231a6212140213042103210a3b892a7a29742a621a6a6b5a1b5b9a593b4ba83ba539253a2615261a62132502130a4b9a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b392b35293ba83ba53526132502130a9b892a7a297b9a5a39593b498b35293ba833250a9b8a3b893b892a7a297b9a598a5a9b398b385b3))).map Grid.toRows)
private def box26376_11_gram38_run32 : Option (Grid 12) := box26376_11_gram38_run32Rows.map Grid.ofRows
private theorem box26376_11_gram38_run32_eq : (box26376_11_gram38_run0.bind (run row26376Orientation.signs 32 0xa294a9b3a4b3a2b392b3ba83a492a392a972ba62b261a2614231a6212140213042103210a3b892a7a29742a621a6a6b5a1b5b9a593b4ba83ba539253a2615261a62132502130a4b9a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b392b35293ba83ba53526132502130a9b892a7a297b9a5a39593b498b35293ba833250a9b8a3b893b892a7a297b9a598a5a9b398b385b3)) = box26376_11_gram38_run32 := by decide +kernel

private def box26376_11_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram38_run32.bind (run row26376Orientation.signs 32 0xa294a9b3a4b3a2b392b3ba83a492a392a972ba62b261a2614231a6212140213042103210a3b892a7a29742a621a6a6b5a1b5b9a593b4ba83ba539253a2615261a62132502130a4b9a9b8a3b892a7a297a6b5))).map Grid.toRows)
private def box26376_11_gram38_run64 : Option (Grid 12) := box26376_11_gram38_run64Rows.map Grid.ofRows
private theorem box26376_11_gram38_run64_eq : (box26376_11_gram38_run32.bind (run row26376Orientation.signs 32 0xa294a9b3a4b3a2b392b3ba83a492a392a972ba62b261a2614231a6212140213042103210a3b892a7a29742a621a6a6b5a1b5b9a593b4ba83ba539253a2615261a62132502130a4b9a9b8a3b892a7a297a6b5)) = box26376_11_gram38_run64 := by decide +kernel

private def box26376_11_gram38_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram38_run64.bind (run row26376Orientation.signs 9 0xa294a9b3a4b3a2b392b3ba83a492a392a972))).map Grid.toRows)
private def box26376_11_gram38_run96 : Option (Grid 12) := box26376_11_gram38_run96Rows.map Grid.ofRows
private theorem box26376_11_gram38_run96_eq : (box26376_11_gram38_run64.bind (run row26376Orientation.signs 9 0xa294a9b3a4b3a2b392b3ba83a492a392a972)) = box26376_11_gram38_run96 := by decide +kernel

private theorem box26376_11_gram38_run : box26376_11_gram37_left.bind (run row26376Orientation.signs 105 0xa294a9b3a4b3a2b392b3ba83a492a392a972ba62b261a2614231a6212140213042103210a3b892a7a29742a621a6a6b5a1b5b9a593b4ba83ba539253a2615261a62132502130a4b9a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b392b35293ba83ba53526132502130a9b892a7a297b9a5a39593b498b35293ba833250a9b8a3b893b892a7a297b9a598a5a9b398b385b35293ba83ba538561526198412160325092a7a297b9a598a5a495a395a9b3ba83814350b16031a4b8a3b8a395a9b384b354b391b3ba83b953b04363b153b1b431) = box26376_11_gram38_run96 :=
  run_from_eq row26376Orientation.signs 32 73 0xa294a9b3a4b3a2b392b3ba83a492a392a972ba62b261a2614231a6212140213042103210a3b892a7a29742a621a6a6b5a1b5b9a593b4ba83ba539253a2615261a62132502130a4b9a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b392b35293ba83ba53526132502130a9b892a7a297b9a5a39593b498b35293ba833250a9b8a3b893b892a7a297b9a598a5a9b398b385b35293ba83ba538561526198412160325092a7a297b9a598a5a495a395a9b3ba83814350b16031a4b8a3b8a395a9b384b354b391b3ba83b953b04363b153b1b431 box26376_11_gram38_run0_eq (run_from_eq row26376Orientation.signs 32 41 0xa294a9b3a4b3a2b392b3ba83a492a392a972ba62b261a2614231a6212140213042103210a3b892a7a29742a621a6a6b5a1b5b9a593b4ba83ba539253a2615261a62132502130a4b9a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b392b35293ba83ba53526132502130a9b892a7a297b9a5a39593b498b35293ba833250a9b8a3b893b892a7a297b9a598a5a9b398b385b3 box26376_11_gram38_run32_eq (run_from_eq row26376Orientation.signs 32 9 0xa294a9b3a4b3a2b392b3ba83a492a392a972ba62b261a2614231a6212140213042103210a3b892a7a29742a621a6a6b5a1b5b9a593b4ba83ba539253a2615261a62132502130a4b9a9b8a3b892a7a297a6b5 box26376_11_gram38_run64_eq (box26376_11_gram38_run96_eq)))

def box26376_11_gram38 : Tree 12 := .close 105 0xa294a9b3a4b3a2b392b3ba83a492a392a972ba62b261a2614231a6212140213042103210a3b892a7a29742a621a6a6b5a1b5b9a593b4ba83ba539253a2615261a62132502130a4b9a9b8a3b892a7a297a6b5a1b5b9a5a39593b498b392b35293ba83ba53526132502130a9b892a7a297b9a5a39593b498b35293ba833250a9b8a3b893b892a7a297b9a598a5a9b398b385b35293ba83ba538561526198412160325092a7a297b9a598a5a495a395a9b3ba83814350b16031a4b8a3b8a395a9b384b354b391b3ba83b953b04363b153b1b431
private theorem box26376_11_gram38_checked : box26376_11_gram38.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box26376_11_gram38_run (by decide +kernel)

private def box26376_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram37_right.bind (run row26376Orientation.signs 9 0x81b38143984198b384b391b3b95353b1b431))).map Grid.toRows)
private def box26376_11_gram39_run0 : Option (Grid 12) := box26376_11_gram39_run0Rows.map Grid.ofRows
private theorem box26376_11_gram39_run0_eq : (box26376_11_gram37_right.bind (run row26376Orientation.signs 9 0x81b38143984198b384b391b3b95353b1b431)) = box26376_11_gram39_run0 := by decide +kernel

private theorem box26376_11_gram39_run : box26376_11_gram37_right.bind (run row26376Orientation.signs 9 0x81b38143984198b384b391b3b95353b1b431) = box26376_11_gram39_run0 :=
  box26376_11_gram39_run0_eq

private def box26376_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram39_run0 0 0 1 11 (120214329409718) false).map Grid.toRows)
private def box26376_11_gram39_left : Option (Grid 12) := box26376_11_gram39_leftRows.map Grid.ofRows
private theorem box26376_11_gram39_left_eq : splitChild? row26376Orientation.signs box26376_11_gram39_run0 0 0 1 11 (120214329409718) false = box26376_11_gram39_left := by decide +kernel

private def box26376_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram39_run0 0 0 1 11 (120214329409718) true).map Grid.toRows)
private def box26376_11_gram39_right : Option (Grid 12) := box26376_11_gram39_rightRows.map Grid.ofRows
private theorem box26376_11_gram39_right_eq : splitChild? row26376Orientation.signs box26376_11_gram39_run0 0 0 1 11 (120214329409718) true = box26376_11_gram39_right := by decide +kernel

private def box26376_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram39_left.bind (run row26376Orientation.signs 32 0x321032b921a892a7a297a1b5ba53b9539253a281b2618261526121b03250a9b892a782b6a39593b4a9b398b381b3b95398b186b165b153b150b1ba81b431b031))).map Grid.toRows)
private def box26376_11_gram40_run0 : Option (Grid 12) := box26376_11_gram40_run0Rows.map Grid.ofRows
private theorem box26376_11_gram40_run0_eq : (box26376_11_gram39_left.bind (run row26376Orientation.signs 32 0x321032b921a892a7a297a1b5ba53b9539253a281b2618261526121b03250a9b892a782b6a39593b4a9b398b381b3b95398b186b165b153b150b1ba81b431b031)) = box26376_11_gram40_run0 := by decide +kernel

private theorem box26376_11_gram40_run : box26376_11_gram39_left.bind (run row26376Orientation.signs 32 0x321032b921a892a7a297a1b5ba53b9539253a281b2618261526121b03250a9b892a782b6a39593b4a9b398b381b3b95398b186b165b153b150b1ba81b431b031) = box26376_11_gram40_run0 :=
  box26376_11_gram40_run0_eq

def box26376_11_gram40 : Tree 12 := .close 32 0x321032b921a892a7a297a1b5ba53b9539253a281b2618261526121b03250a9b892a782b6a39593b4a9b398b381b3b95398b186b165b153b150b1ba81b431b031
private theorem box26376_11_gram40_checked : box26376_11_gram40.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box26376_11_gram40_run (by decide +kernel)

private def box26376_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram39_right.bind (run row26376Orientation.signs 28 0x321032a821a8a29782b6a1b5a9b3ba53925386b1b261526121b0325092a761b5a395b16593b4a9b381b3b95365b153b150b1ba81b431b031))).map Grid.toRows)
private def box26376_11_gram41_run0 : Option (Grid 12) := box26376_11_gram41_run0Rows.map Grid.ofRows
private theorem box26376_11_gram41_run0_eq : (box26376_11_gram39_right.bind (run row26376Orientation.signs 28 0x321032a821a8a29782b6a1b5a9b3ba53925386b1b261526121b0325092a761b5a395b16593b4a9b381b3b95365b153b150b1ba81b431b031)) = box26376_11_gram41_run0 := by decide +kernel

private theorem box26376_11_gram41_run : box26376_11_gram39_right.bind (run row26376Orientation.signs 28 0x321032a821a8a29782b6a1b5a9b3ba53925386b1b261526121b0325092a761b5a395b16593b4a9b381b3b95365b153b150b1ba81b431b031) = box26376_11_gram41_run0 :=
  box26376_11_gram41_run0_eq

def box26376_11_gram41 : Tree 12 := .close 28 0x321032a821a8a29782b6a1b5a9b3ba53925386b1b261526121b0325092a761b5a395b16593b4a9b381b3b95365b153b150b1ba81b431b031
private theorem box26376_11_gram41_checked : box26376_11_gram41.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box26376_11_gram41_run (by decide +kernel)

def box26376_11_gram39 : Tree 12 := .split 9 0x81b38143984198b384b391b3b95353b1b431 1 11 (120214329409718) box26376_11_gram40 box26376_11_gram41
private theorem box26376_11_gram39_checked : box26376_11_gram39.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box26376_11_gram39_run box26376_11_gram39_left_eq box26376_11_gram39_right_eq box26376_11_gram40_checked box26376_11_gram41_checked

def box26376_11_gram37 : Tree 12 := .split 6 0x52612160a395a9b3a3b853b1 3 11 (-54968978495448) box26376_11_gram38 box26376_11_gram39
private theorem box26376_11_gram37_checked : box26376_11_gram37.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box26376_11_gram37_run box26376_11_gram37_left_eq box26376_11_gram37_right_eq box26376_11_gram38_checked box26376_11_gram39_checked

private theorem box26376_11_gram42_run : box26376_11_gram36_right.bind (run row26376Orientation.signs 0 0x0) = box26376_11_gram36_right :=
  run_from_zero row26376Orientation.signs 0 box26376_11_gram36_right

private def box26376_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram36_right 0 0 3 11 (-35320306435215) false).map Grid.toRows)
private def box26376_11_gram42_left : Option (Grid 12) := box26376_11_gram42_leftRows.map Grid.ofRows
private theorem box26376_11_gram42_left_eq : splitChild? row26376Orientation.signs box26376_11_gram36_right 0 0 3 11 (-35320306435215) false = box26376_11_gram42_left := by decide +kernel

private def box26376_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram36_right 0 0 3 11 (-35320306435215) true).map Grid.toRows)
private def box26376_11_gram42_right : Option (Grid 12) := box26376_11_gram42_rightRows.map Grid.ofRows
private theorem box26376_11_gram42_right_eq : splitChild? row26376Orientation.signs box26376_11_gram36_right 0 0 3 11 (-35320306435215) true = box26376_11_gram42_right := by decide +kernel

private def box26376_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram42_left.bind (run row26376Orientation.signs 6 0x3210814321b084b3b431b031))).map Grid.toRows)
private def box26376_11_gram43_run0 : Option (Grid 12) := box26376_11_gram43_run0Rows.map Grid.ofRows
private theorem box26376_11_gram43_run0_eq : (box26376_11_gram42_left.bind (run row26376Orientation.signs 6 0x3210814321b084b3b431b031)) = box26376_11_gram43_run0 := by decide +kernel

private theorem box26376_11_gram43_run : box26376_11_gram42_left.bind (run row26376Orientation.signs 6 0x3210814321b084b3b431b031) = box26376_11_gram43_run0 :=
  box26376_11_gram43_run0_eq

private def box26376_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram43_run0 0 0 1 11 (120214329409718) false).map Grid.toRows)
private def box26376_11_gram43_left : Option (Grid 12) := box26376_11_gram43_leftRows.map Grid.ofRows
private theorem box26376_11_gram43_left_eq : splitChild? row26376Orientation.signs box26376_11_gram43_run0 0 0 1 11 (120214329409718) false = box26376_11_gram43_left := by decide +kernel

private def box26376_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram43_run0 0 0 1 11 (120214329409718) true).map Grid.toRows)
private def box26376_11_gram43_right : Option (Grid 12) := box26376_11_gram43_rightRows.map Grid.ofRows
private theorem box26376_11_gram43_right_eq : splitChild? row26376Orientation.signs box26376_11_gram43_run0 0 0 1 11 (120214329409718) true = box26376_11_gram43_right := by decide +kernel

private def box26376_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram43_left.bind (run row26376Orientation.signs 23 0x321032b921a892a7a2979253a9b1ba81a281b2618261526121b0321082b691b381b386b165b153b1b261b03121b0))).map Grid.toRows)
private def box26376_11_gram44_run0 : Option (Grid 12) := box26376_11_gram44_run0Rows.map Grid.ofRows
private theorem box26376_11_gram44_run0_eq : (box26376_11_gram43_left.bind (run row26376Orientation.signs 23 0x321032b921a892a7a2979253a9b1ba81a281b2618261526121b0321082b691b381b386b165b153b1b261b03121b0)) = box26376_11_gram44_run0 := by decide +kernel

private theorem box26376_11_gram44_run : box26376_11_gram43_left.bind (run row26376Orientation.signs 23 0x321032b921a892a7a2979253a9b1ba81a281b2618261526121b0321082b691b381b386b165b153b1b261b03121b0) = box26376_11_gram44_run0 :=
  box26376_11_gram44_run0_eq

def box26376_11_gram44 : Tree 12 := .close 23 0x321032b921a892a7a2979253a9b1ba81a281b2618261526121b0321082b691b381b386b165b153b1b261b03121b0
private theorem box26376_11_gram44_checked : box26376_11_gram44.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box26376_11_gram44_run (by decide +kernel)

private def box26376_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram43_right.bind (run row26376Orientation.signs 28 0x321032b921a892a7a29782b6a9b3925386b1ba81a281b2618261526121b0a3b882b6a1b561b5b16593b481b3b95365b153b1ba81b431b031))).map Grid.toRows)
private def box26376_11_gram45_run0 : Option (Grid 12) := box26376_11_gram45_run0Rows.map Grid.ofRows
private theorem box26376_11_gram45_run0_eq : (box26376_11_gram43_right.bind (run row26376Orientation.signs 28 0x321032b921a892a7a29782b6a9b3925386b1ba81a281b2618261526121b0a3b882b6a1b561b5b16593b481b3b95365b153b1ba81b431b031)) = box26376_11_gram45_run0 := by decide +kernel

private theorem box26376_11_gram45_run : box26376_11_gram43_right.bind (run row26376Orientation.signs 28 0x321032b921a892a7a29782b6a9b3925386b1ba81a281b2618261526121b0a3b882b6a1b561b5b16593b481b3b95365b153b1ba81b431b031) = box26376_11_gram45_run0 :=
  box26376_11_gram45_run0_eq

def box26376_11_gram45 : Tree 12 := .close 28 0x321032b921a892a7a29782b6a9b3925386b1ba81a281b2618261526121b0a3b882b6a1b561b5b16593b481b3b95365b153b1ba81b431b031
private theorem box26376_11_gram45_checked : box26376_11_gram45.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box26376_11_gram45_run (by decide +kernel)

def box26376_11_gram43 : Tree 12 := .split 6 0x3210814321b084b3b431b031 1 11 (120214329409718) box26376_11_gram44 box26376_11_gram45
private theorem box26376_11_gram43_checked : box26376_11_gram43.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box26376_11_gram43_run box26376_11_gram43_left_eq box26376_11_gram43_right_eq box26376_11_gram44_checked box26376_11_gram45_checked

private def box26376_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram42_right.bind (run row26376Orientation.signs 28 0xa681b26121b0a29792b391b3b26121b03210a9b1b26121b0b261b03121b0b16565b3814363b1b26121b063b484b391b3b95353b1b431b031))).map Grid.toRows)
private def box26376_11_gram46_run0 : Option (Grid 12) := box26376_11_gram46_run0Rows.map Grid.ofRows
private theorem box26376_11_gram46_run0_eq : (box26376_11_gram42_right.bind (run row26376Orientation.signs 28 0xa681b26121b0a29792b391b3b26121b03210a9b1b26121b0b261b03121b0b16565b3814363b1b26121b063b484b391b3b95353b1b431b031)) = box26376_11_gram46_run0 := by decide +kernel

private theorem box26376_11_gram46_run : box26376_11_gram42_right.bind (run row26376Orientation.signs 28 0xa681b26121b0a29792b391b3b26121b03210a9b1b26121b0b261b03121b0b16565b3814363b1b26121b063b484b391b3b95353b1b431b031) = box26376_11_gram46_run0 :=
  box26376_11_gram46_run0_eq

private def box26376_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram46_run0 0 0 1 11 (119945906451285) false).map Grid.toRows)
private def box26376_11_gram46_left : Option (Grid 12) := box26376_11_gram46_leftRows.map Grid.ofRows
private theorem box26376_11_gram46_left_eq : splitChild? row26376Orientation.signs box26376_11_gram46_run0 0 0 1 11 (119945906451285) false = box26376_11_gram46_left := by decide +kernel

private def box26376_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram46_run0 0 0 1 11 (119945906451285) true).map Grid.toRows)
private def box26376_11_gram46_right : Option (Grid 12) := box26376_11_gram46_rightRows.map Grid.ofRows
private theorem box26376_11_gram46_right_eq : splitChild? row26376Orientation.signs box26376_11_gram46_run0 0 0 1 11 (119945906451285) true = box26376_11_gram46_right := by decide +kernel

private def box26376_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram46_left.bind (run row26376Orientation.signs 32 0x21a8a29782b6a16592b3b9538143a9b1a681b261a62121b0321092a7a297a16593b465b384b392b391b3b953a9b163b153b1b261a261b431b031a62121b03210))).map Grid.toRows)
private def box26376_11_gram47_run0 : Option (Grid 12) := box26376_11_gram47_run0Rows.map Grid.ofRows
private theorem box26376_11_gram47_run0_eq : (box26376_11_gram46_left.bind (run row26376Orientation.signs 32 0x21a8a29782b6a16592b3b9538143a9b1a681b261a62121b0321092a7a297a16593b465b384b392b391b3b953a9b163b153b1b261a261b431b031a62121b03210)) = box26376_11_gram47_run0 := by decide +kernel

private theorem box26376_11_gram47_run : box26376_11_gram46_left.bind (run row26376Orientation.signs 32 0x21a8a29782b6a16592b3b9538143a9b1a681b261a62121b0321092a7a297a16593b465b384b392b391b3b953a9b163b153b1b261a261b431b031a62121b03210) = box26376_11_gram47_run0 :=
  box26376_11_gram47_run0_eq

def box26376_11_gram47 : Tree 12 := .close 32 0x21a8a29782b6a16592b3b9538143a9b1a681b261a62121b0321092a7a297a16593b465b384b392b391b3b953a9b163b153b1b261a261b431b031a62121b03210
private theorem box26376_11_gram47_checked : box26376_11_gram47.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box26376_11_gram47_run (by decide +kernel)

private def box26376_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram46_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a29782b6a16592b3b9538143a972a9b165b153b1a681b261a261a62121b03210a297a1b561b5b16565b384b392b391b3b95353b1ba81b431b03121b03210))).map Grid.toRows)
private def box26376_11_gram48_run0 : Option (Grid 12) := box26376_11_gram48_run0Rows.map Grid.ofRows
private theorem box26376_11_gram48_run0_eq : (box26376_11_gram46_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a29782b6a16592b3b9538143a972a9b165b153b1a681b261a261a62121b03210a297a1b561b5b16565b384b392b391b3b95353b1ba81b431b03121b03210)) = box26376_11_gram48_run0 := by decide +kernel

private def box26376_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram48_run0.bind (run row26376Orientation.signs 3 0x321032b921a8))).map Grid.toRows)
private def box26376_11_gram48_run32 : Option (Grid 12) := box26376_11_gram48_run32Rows.map Grid.ofRows
private theorem box26376_11_gram48_run32_eq : (box26376_11_gram48_run0.bind (run row26376Orientation.signs 3 0x321032b921a8)) = box26376_11_gram48_run32 := by decide +kernel

private theorem box26376_11_gram48_run : box26376_11_gram46_right.bind (run row26376Orientation.signs 35 0x321032b921a892a7a29782b6a16592b3b9538143a972a9b165b153b1a681b261a261a62121b03210a297a1b561b5b16565b384b392b391b3b95353b1ba81b431b03121b03210) = box26376_11_gram48_run32 :=
  run_from_eq row26376Orientation.signs 32 3 0x321032b921a892a7a29782b6a16592b3b9538143a972a9b165b153b1a681b261a261a62121b03210a297a1b561b5b16565b384b392b391b3b95353b1ba81b431b03121b03210 box26376_11_gram48_run0_eq (box26376_11_gram48_run32_eq)

def box26376_11_gram48 : Tree 12 := .close 35 0x321032b921a892a7a29782b6a16592b3b9538143a972a9b165b153b1a681b261a261a62121b03210a297a1b561b5b16565b384b392b391b3b95353b1ba81b431b03121b03210
private theorem box26376_11_gram48_checked : box26376_11_gram48.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box26376_11_gram48_run (by decide +kernel)

def box26376_11_gram46 : Tree 12 := .split 28 0xa681b26121b0a29792b391b3b26121b03210a9b1b26121b0b261b03121b0b16565b3814363b1b26121b063b484b391b3b95353b1b431b031 1 11 (119945906451285) box26376_11_gram47 box26376_11_gram48
private theorem box26376_11_gram46_checked : box26376_11_gram46.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box26376_11_gram46_run box26376_11_gram46_left_eq box26376_11_gram46_right_eq box26376_11_gram47_checked box26376_11_gram48_checked

def box26376_11_gram42 : Tree 12 := .split 0 0x0 3 11 (-35320306435215) box26376_11_gram43 box26376_11_gram46
private theorem box26376_11_gram42_checked : box26376_11_gram42.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box26376_11_gram42_run box26376_11_gram42_left_eq box26376_11_gram42_right_eq box26376_11_gram43_checked box26376_11_gram46_checked

def box26376_11_gram36 : Tree 12 := .split 20 0xb16565b1b16565b1b16565b13210b16565b15041b16591b465b1b4615461a6b861b586b1ba81b261 3 11 (-45144642465331) box26376_11_gram37 box26376_11_gram42
theorem box26376_11_gram36_checked : box26376_11_gram36.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box26376_11_gram36_run box26376_11_gram36_left_eq box26376_11_gram36_right_eq box26376_11_gram37_checked box26376_11_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
