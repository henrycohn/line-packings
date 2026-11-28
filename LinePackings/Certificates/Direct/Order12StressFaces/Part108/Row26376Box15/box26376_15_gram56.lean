module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box15.Bounds

/-! # Gram checks for row 26376 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram32_right.bind (run row26376Orientation.signs 22 0xb16565b1b16565b13210b16565b15041b16565b1546163416041a1b561b5a0b5b16586b165b150b1ba81b031))).map Grid.toRows)
private def box26376_15_gram56_run0 : Option (Grid 12) := box26376_15_gram56_run0Rows.map Grid.ofRows
private theorem box26376_15_gram56_run0_eq : (box26376_15_gram32_right.bind (run row26376Orientation.signs 22 0xb16565b1b16565b13210b16565b15041b16565b1546163416041a1b561b5a0b5b16586b165b150b1ba81b031)) = box26376_15_gram56_run0 := by decide +kernel

private theorem box26376_15_gram56_run : box26376_15_gram32_right.bind (run row26376Orientation.signs 22 0xb16565b1b16565b13210b16565b15041b16565b1546163416041a1b561b5a0b5b16586b165b150b1ba81b031) = box26376_15_gram56_run0 :=
  box26376_15_gram56_run0_eq

private def box26376_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram56_run0 0 0 3 11 (-48501970733592) false).map Grid.toRows)
private def box26376_15_gram56_left : Option (Grid 12) := box26376_15_gram56_leftRows.map Grid.ofRows
private theorem box26376_15_gram56_left_eq : splitChild? row26376Orientation.signs box26376_15_gram56_run0 0 0 3 11 (-48501970733592) false = box26376_15_gram56_left := by decide +kernel

private def box26376_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram56_run0 0 0 3 11 (-48501970733592) true).map Grid.toRows)
private def box26376_15_gram56_right : Option (Grid 12) := box26376_15_gram56_rightRows.map Grid.ofRows
private theorem box26376_15_gram56_right_eq : splitChild? row26376Orientation.signs box26376_15_gram56_run0 0 0 3 11 (-48501970733592) true = box26376_15_gram56_right := by decide +kernel

private def box26376_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram56_left.bind (run row26376Orientation.signs 8 0xa395a9b38143a3b884b353b15261b431))).map Grid.toRows)
private def box26376_15_gram57_run0 : Option (Grid 12) := box26376_15_gram57_run0Rows.map Grid.ofRows
private theorem box26376_15_gram57_run0_eq : (box26376_15_gram56_left.bind (run row26376Orientation.signs 8 0xa395a9b38143a3b884b353b15261b431)) = box26376_15_gram57_run0 := by decide +kernel

private theorem box26376_15_gram57_run : box26376_15_gram56_left.bind (run row26376Orientation.signs 8 0xa395a9b38143a3b884b353b15261b431) = box26376_15_gram57_run0 :=
  box26376_15_gram57_run0_eq

private def box26376_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram57_run0 0 0 3 11 (-57814770123587) false).map Grid.toRows)
private def box26376_15_gram57_left : Option (Grid 12) := box26376_15_gram57_leftRows.map Grid.ofRows
private theorem box26376_15_gram57_left_eq : splitChild? row26376Orientation.signs box26376_15_gram57_run0 0 0 3 11 (-57814770123587) false = box26376_15_gram57_left := by decide +kernel

private def box26376_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram57_run0 0 0 3 11 (-57814770123587) true).map Grid.toRows)
private def box26376_15_gram57_right : Option (Grid 12) := box26376_15_gram57_rightRows.map Grid.ofRows
private theorem box26376_15_gram57_right_eq : splitChild? row26376Orientation.signs box26376_15_gram57_run0 0 0 3 11 (-57814770123587) true = box26376_15_gram57_right := by decide +kernel

private def box26376_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram57_left.bind (run row26376Orientation.signs 32 0x93a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5b9a5a19593b498b391b3ba83ba539253a2615261a62132502130a620a9b8a3b892a7a297a6b5a1b591b5a0b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba5392533250a9b893b892a7a297b9a5a39593b498b35293ba833250a9b893b892a7a297b9a598a5a39593b4a9b398b385b3ba83b953925350b185615261984121603250a3b8a39593b491b49864a9b386b384b3ba83b953b043604363b153b150b1b431b031))).map Grid.toRows)
private def box26376_15_gram58_run0 : Option (Grid 12) := box26376_15_gram58_run0Rows.map Grid.ofRows
private theorem box26376_15_gram58_run0_eq : (box26376_15_gram57_left.bind (run row26376Orientation.signs 32 0x93a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5b9a5a19593b498b391b3ba83ba539253a2615261a62132502130a620a9b8a3b892a7a297a6b5a1b591b5a0b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba5392533250a9b893b892a7a297b9a5a39593b498b35293ba833250a9b893b892a7a297b9a598a5a39593b4a9b398b385b3ba83b953925350b185615261984121603250a3b8a39593b491b49864a9b386b384b3ba83b953b043604363b153b150b1b431b031)) = box26376_15_gram58_run0 := by decide +kernel

private def box26376_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram58_run0.bind (run row26376Orientation.signs 32 0x93a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5b9a5a19593b498b391b3ba83ba539253a2615261a62132502130a620a9b8a3b892a7a297a6b5a1b591b5a0b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba5392533250a9b893b892a7a297b9a5a39593b498b35293ba833250a9b893b892a7a297b9a5))).map Grid.toRows)
private def box26376_15_gram58_run32 : Option (Grid 12) := box26376_15_gram58_run32Rows.map Grid.ofRows
private theorem box26376_15_gram58_run32_eq : (box26376_15_gram58_run0.bind (run row26376Orientation.signs 32 0x93a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5b9a5a19593b498b391b3ba83ba539253a2615261a62132502130a620a9b8a3b892a7a297a6b5a1b591b5a0b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba5392533250a9b893b892a7a297b9a5a39593b498b35293ba833250a9b893b892a7a297b9a5)) = box26376_15_gram58_run32 := by decide +kernel

private def box26376_15_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram58_run32.bind (run row26376Orientation.signs 32 0x93a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5b9a5a19593b498b391b3ba83ba539253a2615261a62132502130a620a9b8a3b892a7a297a6b5a1b591b5a0b5b9a5a39593b498b35293ba83ba5392535261))).map Grid.toRows)
private def box26376_15_gram58_run64 : Option (Grid 12) := box26376_15_gram58_run64Rows.map Grid.ofRows
private theorem box26376_15_gram58_run64_eq : (box26376_15_gram58_run32.bind (run row26376Orientation.signs 32 0x93a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5b9a5a19593b498b391b3ba83ba539253a2615261a62132502130a620a9b8a3b892a7a297a6b5a1b591b5a0b5b9a5a39593b498b35293ba83ba5392535261)) = box26376_15_gram58_run64 := by decide +kernel

private def box26376_15_gram58_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram58_run64.bind (run row26376Orientation.signs 11 0x93a2a392a972a26121303210a9b8a3b892a7a29721a6))).map Grid.toRows)
private def box26376_15_gram58_run96 : Option (Grid 12) := box26376_15_gram58_run96Rows.map Grid.ofRows
private theorem box26376_15_gram58_run96_eq : (box26376_15_gram58_run64.bind (run row26376Orientation.signs 11 0x93a2a392a972a26121303210a9b8a3b892a7a29721a6)) = box26376_15_gram58_run96 := by decide +kernel

private theorem box26376_15_gram58_run : box26376_15_gram57_left.bind (run row26376Orientation.signs 107 0x93a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5b9a5a19593b498b391b3ba83ba539253a2615261a62132502130a620a9b8a3b892a7a297a6b5a1b591b5a0b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba5392533250a9b893b892a7a297b9a5a39593b498b35293ba833250a9b893b892a7a297b9a598a5a39593b4a9b398b385b3ba83b953925350b185615261984121603250a3b8a39593b491b49864a9b386b384b3ba83b953b043604363b153b150b1b431b031) = box26376_15_gram58_run96 :=
  run_from_eq row26376Orientation.signs 32 75 0x93a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5b9a5a19593b498b391b3ba83ba539253a2615261a62132502130a620a9b8a3b892a7a297a6b5a1b591b5a0b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba5392533250a9b893b892a7a297b9a5a39593b498b35293ba833250a9b893b892a7a297b9a598a5a39593b4a9b398b385b3ba83b953925350b185615261984121603250a3b8a39593b491b49864a9b386b384b3ba83b953b043604363b153b150b1b431b031 box26376_15_gram58_run0_eq (run_from_eq row26376Orientation.signs 32 43 0x93a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5b9a5a19593b498b391b3ba83ba539253a2615261a62132502130a620a9b8a3b892a7a297a6b5a1b591b5a0b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba5392533250a9b893b892a7a297b9a5a39593b498b35293ba833250a9b893b892a7a297b9a5 box26376_15_gram58_run32_eq (run_from_eq row26376Orientation.signs 32 11 0x93a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5b9a5a19593b498b391b3ba83ba539253a2615261a62132502130a620a9b8a3b892a7a297a6b5a1b591b5a0b5b9a5a39593b498b35293ba83ba5392535261 box26376_15_gram58_run64_eq (box26376_15_gram58_run96_eq)))

def box26376_15_gram58 : Tree 12 := .close 107 0x93a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5b9a5a19593b498b391b3ba83ba539253a2615261a62132502130a620a9b8a3b892a7a297a6b5a1b591b5a0b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba5392533250a9b893b892a7a297b9a5a39593b498b35293ba833250a9b893b892a7a297b9a598a5a39593b4a9b398b385b3ba83b953925350b185615261984121603250a3b8a39593b491b49864a9b386b384b3ba83b953b043604363b153b150b1b431b031
private theorem box26376_15_gram58_checked : box26376_15_gram58.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram58_run (by decide +kernel)

private def box26376_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram57_right.bind (run row26376Orientation.signs 31 0x52933250529332505293325092a7a297a9b898b392a798a598b4a9b385b3ba8385b1984198a5a395a9b381b38143856184b391b3b95353b150b1b431b031))).map Grid.toRows)
private def box26376_15_gram59_run0 : Option (Grid 12) := box26376_15_gram59_run0Rows.map Grid.ofRows
private theorem box26376_15_gram59_run0_eq : (box26376_15_gram57_right.bind (run row26376Orientation.signs 31 0x52933250529332505293325092a7a297a9b898b392a798a598b4a9b385b3ba8385b1984198a5a395a9b381b38143856184b391b3b95353b150b1b431b031)) = box26376_15_gram59_run0 := by decide +kernel

private theorem box26376_15_gram59_run : box26376_15_gram57_right.bind (run row26376Orientation.signs 31 0x52933250529332505293325092a7a297a9b898b392a798a598b4a9b385b3ba8385b1984198a5a395a9b381b38143856184b391b3b95353b150b1b431b031) = box26376_15_gram59_run0 :=
  box26376_15_gram59_run0_eq

private def box26376_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram59_run0 0 0 1 11 (118818422753251) false).map Grid.toRows)
private def box26376_15_gram59_left : Option (Grid 12) := box26376_15_gram59_leftRows.map Grid.ofRows
private theorem box26376_15_gram59_left_eq : splitChild? row26376Orientation.signs box26376_15_gram59_run0 0 0 1 11 (118818422753251) false = box26376_15_gram59_left := by decide +kernel

private def box26376_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram59_run0 0 0 1 11 (118818422753251) true).map Grid.toRows)
private def box26376_15_gram59_right : Option (Grid 12) := box26376_15_gram59_rightRows.map Grid.ofRows
private theorem box26376_15_gram59_right_eq : splitChild? row26376Orientation.signs box26376_15_gram59_run0 0 0 1 11 (118818422753251) true = box26376_15_gram59_right := by decide +kernel

private def box26376_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram59_left.bind (run row26376Orientation.signs 31 0xa0626052a0b1a681ba61a2615261a62121b0a297a6b5a1b55293ba83ba53925386b1b261526121b03250a9b8a39593b4b95365b153b160b150b1b431b031))).map Grid.toRows)
private def box26376_15_gram60_run0 : Option (Grid 12) := box26376_15_gram60_run0Rows.map Grid.ofRows
private theorem box26376_15_gram60_run0_eq : (box26376_15_gram59_left.bind (run row26376Orientation.signs 31 0xa0626052a0b1a681ba61a2615261a62121b0a297a6b5a1b55293ba83ba53925386b1b261526121b03250a9b8a39593b4b95365b153b160b150b1b431b031)) = box26376_15_gram60_run0 := by decide +kernel

private theorem box26376_15_gram60_run : box26376_15_gram59_left.bind (run row26376Orientation.signs 31 0xa0626052a0b1a681ba61a2615261a62121b0a297a6b5a1b55293ba83ba53925386b1b261526121b03250a9b8a39593b4b95365b153b160b150b1b431b031) = box26376_15_gram60_run0 :=
  box26376_15_gram60_run0_eq

def box26376_15_gram60 : Tree 12 := .close 31 0xa0626052a0b1a681ba61a2615261a62121b0a297a6b5a1b55293ba83ba53925386b1b261526121b03250a9b8a39593b4b95365b153b160b150b1b431b031
private theorem box26376_15_gram60_checked : box26376_15_gram60.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram59_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram60_run (by decide +kernel)

private def box26376_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram59_right.bind (run row26376Orientation.signs 32 0x312032a821a8a29782b6a39593b4a9b3b293b953925386b153b1ba81b461b261526121603250a1b561b5b16593b481b35293b95365b153b160b150b1ba81b431b0313250))).map Grid.toRows)
private def box26376_15_gram61_run0 : Option (Grid 12) := box26376_15_gram61_run0Rows.map Grid.ofRows
private theorem box26376_15_gram61_run0_eq : (box26376_15_gram59_right.bind (run row26376Orientation.signs 32 0x312032a821a8a29782b6a39593b4a9b3b293b953925386b153b1ba81b461b261526121603250a1b561b5b16593b481b35293b95365b153b160b150b1ba81b431b0313250)) = box26376_15_gram61_run0 := by decide +kernel

private def box26376_15_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram61_run0.bind (run row26376Orientation.signs 2 0x312032a8))).map Grid.toRows)
private def box26376_15_gram61_run32 : Option (Grid 12) := box26376_15_gram61_run32Rows.map Grid.ofRows
private theorem box26376_15_gram61_run32_eq : (box26376_15_gram61_run0.bind (run row26376Orientation.signs 2 0x312032a8)) = box26376_15_gram61_run32 := by decide +kernel

private theorem box26376_15_gram61_run : box26376_15_gram59_right.bind (run row26376Orientation.signs 34 0x312032a821a8a29782b6a39593b4a9b3b293b953925386b153b1ba81b461b261526121603250a1b561b5b16593b481b35293b95365b153b160b150b1ba81b431b0313250) = box26376_15_gram61_run32 :=
  run_from_eq row26376Orientation.signs 32 2 0x312032a821a8a29782b6a39593b4a9b3b293b953925386b153b1ba81b461b261526121603250a1b561b5b16593b481b35293b95365b153b160b150b1ba81b431b0313250 box26376_15_gram61_run0_eq (box26376_15_gram61_run32_eq)

def box26376_15_gram61 : Tree 12 := .close 34 0x312032a821a8a29782b6a39593b4a9b3b293b953925386b153b1ba81b461b261526121603250a1b561b5b16593b481b35293b95365b153b160b150b1ba81b431b0313250
private theorem box26376_15_gram61_checked : box26376_15_gram61.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box26376_15_gram61_run (by decide +kernel)

def box26376_15_gram59 : Tree 12 := .split 31 0x52933250529332505293325092a7a297a9b898b392a798a598b4a9b385b3ba8385b1984198a5a395a9b381b38143856184b391b3b95353b150b1b431b031 1 11 (118818422753251) box26376_15_gram60 box26376_15_gram61
private theorem box26376_15_gram59_checked : box26376_15_gram59.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram57_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram59_run box26376_15_gram59_left_eq box26376_15_gram59_right_eq box26376_15_gram60_checked box26376_15_gram61_checked

def box26376_15_gram57 : Tree 12 := .split 8 0xa395a9b38143a3b884b353b15261b431 3 11 (-57814770123587) box26376_15_gram58 box26376_15_gram59
private theorem box26376_15_gram57_checked : box26376_15_gram57.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box26376_15_gram57_run box26376_15_gram57_left_eq box26376_15_gram57_right_eq box26376_15_gram58_checked box26376_15_gram59_checked

private theorem box26376_15_gram62_run : box26376_15_gram56_right.bind (run row26376Orientation.signs 0 0x0) = box26376_15_gram56_right :=
  run_from_zero row26376Orientation.signs 0 box26376_15_gram56_right

private def box26376_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram56_right 0 0 3 11 (-39189171343597) false).map Grid.toRows)
private def box26376_15_gram62_left : Option (Grid 12) := box26376_15_gram62_leftRows.map Grid.ofRows
private theorem box26376_15_gram62_left_eq : splitChild? row26376Orientation.signs box26376_15_gram56_right 0 0 3 11 (-39189171343597) false = box26376_15_gram62_left := by decide +kernel

private def box26376_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram56_right 0 0 3 11 (-39189171343597) true).map Grid.toRows)
private def box26376_15_gram62_right : Option (Grid 12) := box26376_15_gram62_rightRows.map Grid.ofRows
private theorem box26376_15_gram62_right_eq : splitChild? row26376Orientation.signs box26376_15_gram56_right 0 0 3 11 (-39189171343597) true = box26376_15_gram62_right := by decide +kernel

private def box26376_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram62_left.bind (run row26376Orientation.signs 6 0x81b38143526184b3b431b031))).map Grid.toRows)
private def box26376_15_gram63_run0 : Option (Grid 12) := box26376_15_gram63_run0Rows.map Grid.ofRows
private theorem box26376_15_gram63_run0_eq : (box26376_15_gram62_left.bind (run row26376Orientation.signs 6 0x81b38143526184b3b431b031)) = box26376_15_gram63_run0 := by decide +kernel

private theorem box26376_15_gram63_run : box26376_15_gram62_left.bind (run row26376Orientation.signs 6 0x81b38143526184b3b431b031) = box26376_15_gram63_run0 :=
  box26376_15_gram63_run0_eq

private def box26376_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram63_run0 0 0 1 11 (118818422753251) false).map Grid.toRows)
private def box26376_15_gram63_left : Option (Grid 12) := box26376_15_gram63_leftRows.map Grid.ofRows
private theorem box26376_15_gram63_left_eq : splitChild? row26376Orientation.signs box26376_15_gram63_run0 0 0 1 11 (118818422753251) false = box26376_15_gram63_left := by decide +kernel

private def box26376_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram63_run0 0 0 1 11 (118818422753251) true).map Grid.toRows)
private def box26376_15_gram63_right : Option (Grid 12) := box26376_15_gram63_rightRows.map Grid.ofRows
private theorem box26376_15_gram63_right_eq : splitChild? row26376Orientation.signs box26376_15_gram63_run0 0 0 1 11 (118818422753251) true = box26376_15_gram63_right := by decide +kernel

private def box26376_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram63_left.bind (run row26376Orientation.signs 32 0xa092a972a06292b1a0b1a681b261a261a62121b092a7a2979253a9b186b1ba81a681b261a2615261603121b03250a6b890b491b381b3b95386b165b163b153b150b1ba81b261b431b03121b0))).map Grid.toRows)
private def box26376_15_gram64_run0 : Option (Grid 12) := box26376_15_gram64_run0Rows.map Grid.ofRows
private theorem box26376_15_gram64_run0_eq : (box26376_15_gram63_left.bind (run row26376Orientation.signs 32 0xa092a972a06292b1a0b1a681b261a261a62121b092a7a2979253a9b186b1ba81a681b261a2615261603121b03250a6b890b491b381b3b95386b165b163b153b150b1ba81b261b431b03121b0)) = box26376_15_gram64_run0 := by decide +kernel

private def box26376_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram64_run0.bind (run row26376Orientation.signs 6 0xa092a972a06292b1a0b1a681))).map Grid.toRows)
private def box26376_15_gram64_run32 : Option (Grid 12) := box26376_15_gram64_run32Rows.map Grid.ofRows
private theorem box26376_15_gram64_run32_eq : (box26376_15_gram64_run0.bind (run row26376Orientation.signs 6 0xa092a972a06292b1a0b1a681)) = box26376_15_gram64_run32 := by decide +kernel

private theorem box26376_15_gram64_run : box26376_15_gram63_left.bind (run row26376Orientation.signs 38 0xa092a972a06292b1a0b1a681b261a261a62121b092a7a2979253a9b186b1ba81a681b261a2615261603121b03250a6b890b491b381b3b95386b165b163b153b150b1ba81b261b431b03121b0) = box26376_15_gram64_run32 :=
  run_from_eq row26376Orientation.signs 32 6 0xa092a972a06292b1a0b1a681b261a261a62121b092a7a2979253a9b186b1ba81a681b261a2615261603121b03250a6b890b491b381b3b95386b165b163b153b150b1ba81b261b431b03121b0 box26376_15_gram64_run0_eq (box26376_15_gram64_run32_eq)

def box26376_15_gram64 : Tree 12 := .close 38 0xa092a972a06292b1a0b1a681b261a261a62121b092a7a2979253a9b186b1ba81a681b261a2615261603121b03250a6b890b491b381b3b95386b165b163b153b150b1ba81b261b431b03121b0
private theorem box26376_15_gram64_checked : box26376_15_gram64.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram64_run (by decide +kernel)

private def box26376_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram63_right.bind (run row26376Orientation.signs 32 0xa261a621213061203210a6b821a8a29782b63265a9b381b3925386b165b163b153b160b1ba81b2615261b03121b03250a3b8a1b561b5b16593b481b3b95365b153b150b1ba81b431b031))).map Grid.toRows)
private def box26376_15_gram65_run0 : Option (Grid 12) := box26376_15_gram65_run0Rows.map Grid.ofRows
private theorem box26376_15_gram65_run0_eq : (box26376_15_gram63_right.bind (run row26376Orientation.signs 32 0xa261a621213061203210a6b821a8a29782b63265a9b381b3925386b165b163b153b160b1ba81b2615261b03121b03250a3b8a1b561b5b16593b481b3b95365b153b150b1ba81b431b031)) = box26376_15_gram65_run0 := by decide +kernel

private def box26376_15_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram65_run0.bind (run row26376Orientation.signs 5 0xa261a621213061203210))).map Grid.toRows)
private def box26376_15_gram65_run32 : Option (Grid 12) := box26376_15_gram65_run32Rows.map Grid.ofRows
private theorem box26376_15_gram65_run32_eq : (box26376_15_gram65_run0.bind (run row26376Orientation.signs 5 0xa261a621213061203210)) = box26376_15_gram65_run32 := by decide +kernel

private theorem box26376_15_gram65_run : box26376_15_gram63_right.bind (run row26376Orientation.signs 37 0xa261a621213061203210a6b821a8a29782b63265a9b381b3925386b165b163b153b160b1ba81b2615261b03121b03250a3b8a1b561b5b16593b481b3b95365b153b150b1ba81b431b031) = box26376_15_gram65_run32 :=
  run_from_eq row26376Orientation.signs 32 5 0xa261a621213061203210a6b821a8a29782b63265a9b381b3925386b165b163b153b160b1ba81b2615261b03121b03250a3b8a1b561b5b16593b481b3b95365b153b150b1ba81b431b031 box26376_15_gram65_run0_eq (box26376_15_gram65_run32_eq)

def box26376_15_gram65 : Tree 12 := .close 37 0xa261a621213061203210a6b821a8a29782b63265a9b381b3925386b165b163b153b160b1ba81b2615261b03121b03250a3b8a1b561b5b16593b481b3b95365b153b150b1ba81b431b031
private theorem box26376_15_gram65_checked : box26376_15_gram65.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box26376_15_gram65_run (by decide +kernel)

def box26376_15_gram63 : Tree 12 := .split 6 0x81b38143526184b3b431b031 1 11 (118818422753251) box26376_15_gram64 box26376_15_gram65
private theorem box26376_15_gram63_checked : box26376_15_gram63.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box26376_15_gram63_run box26376_15_gram63_left_eq box26376_15_gram63_right_eq box26376_15_gram64_checked box26376_15_gram65_checked

private def box26376_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram62_right.bind (run row26376Orientation.signs 21 0xb26121b0b26121b0b26121b0b26121b0a681b26121b0a6b8a1b5ba81b26121b0814384b391b3b431b031))).map Grid.toRows)
private def box26376_15_gram66_run0 : Option (Grid 12) := box26376_15_gram66_run0Rows.map Grid.ofRows
private theorem box26376_15_gram66_run0_eq : (box26376_15_gram62_right.bind (run row26376Orientation.signs 21 0xb26121b0b26121b0b26121b0b26121b0a681b26121b0a6b8a1b5ba81b26121b0814384b391b3b431b031)) = box26376_15_gram66_run0 := by decide +kernel

private theorem box26376_15_gram66_run : box26376_15_gram62_right.bind (run row26376Orientation.signs 21 0xb26121b0b26121b0b26121b0b26121b0a681b26121b0a6b8a1b5ba81b26121b0814384b391b3b431b031) = box26376_15_gram66_run0 :=
  box26376_15_gram66_run0_eq

private def box26376_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram66_run0 0 0 1 11 (118818422753251) false).map Grid.toRows)
private def box26376_15_gram66_left : Option (Grid 12) := box26376_15_gram66_leftRows.map Grid.ofRows
private theorem box26376_15_gram66_left_eq : splitChild? row26376Orientation.signs box26376_15_gram66_run0 0 0 1 11 (118818422753251) false = box26376_15_gram66_left := by decide +kernel

private def box26376_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram66_run0 0 0 1 11 (118818422753251) true).map Grid.toRows)
private def box26376_15_gram66_right : Option (Grid 12) := box26376_15_gram66_rightRows.map Grid.ofRows
private theorem box26376_15_gram66_right_eq : splitChild? row26376Orientation.signs box26376_15_gram66_run0 0 0 1 11 (118818422753251) true = box26376_15_gram66_right := by decide +kernel

private def box26376_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram66_left.bind (run row26376Orientation.signs 32 0x21a8a29782b6a1659253a9b152b132b1ba81a681b261a62121b0321092a7a297a16591b3b9539253b261a2615261a62121b03210a2979253a9b165b153b1b2615261b03121b03210))).map Grid.toRows)
private def box26376_15_gram67_run0 : Option (Grid 12) := box26376_15_gram67_run0Rows.map Grid.ofRows
private theorem box26376_15_gram67_run0_eq : (box26376_15_gram66_left.bind (run row26376Orientation.signs 32 0x21a8a29782b6a1659253a9b152b132b1ba81a681b261a62121b0321092a7a297a16591b3b9539253b261a2615261a62121b03210a2979253a9b165b153b1b2615261b03121b03210)) = box26376_15_gram67_run0 := by decide +kernel

private def box26376_15_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram67_run0.bind (run row26376Orientation.signs 4 0x21a8a29782b6a165))).map Grid.toRows)
private def box26376_15_gram67_run32 : Option (Grid 12) := box26376_15_gram67_run32Rows.map Grid.ofRows
private theorem box26376_15_gram67_run32_eq : (box26376_15_gram67_run0.bind (run row26376Orientation.signs 4 0x21a8a29782b6a165)) = box26376_15_gram67_run32 := by decide +kernel

private theorem box26376_15_gram67_run : box26376_15_gram66_left.bind (run row26376Orientation.signs 36 0x21a8a29782b6a1659253a9b152b132b1ba81a681b261a62121b0321092a7a297a16591b3b9539253b261a2615261a62121b03210a2979253a9b165b153b1b2615261b03121b03210) = box26376_15_gram67_run32 :=
  run_from_eq row26376Orientation.signs 32 4 0x21a8a29782b6a1659253a9b152b132b1ba81a681b261a62121b0321092a7a297a16591b3b9539253b261a2615261a62121b03210a2979253a9b165b153b1b2615261b03121b03210 box26376_15_gram67_run0_eq (box26376_15_gram67_run32_eq)

def box26376_15_gram67 : Tree 12 := .close 36 0x21a8a29782b6a1659253a9b152b132b1ba81a681b261a62121b0321092a7a297a16591b3b9539253b261a2615261a62121b03210a2979253a9b165b153b1b2615261b03121b03210
private theorem box26376_15_gram67_checked : box26376_15_gram67.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram66_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram67_run (by decide +kernel)

private def box26376_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram66_right.bind (run row26376Orientation.signs 32 0xa094a48390a2a972a062a681a281a081a3616031a62121b092a7a29782b6b165a165a06584b392b3b95381438043a9b165b163b153b1a681b461b261a2616341b431b031a62121b03250a297a1b561b5b16593b484b391b3b9539253a9b165b153b152b150b1ba81b2615261b431b03121b03210))).map Grid.toRows)
private def box26376_15_gram68_run0 : Option (Grid 12) := box26376_15_gram68_run0Rows.map Grid.ofRows
private theorem box26376_15_gram68_run0_eq : (box26376_15_gram66_right.bind (run row26376Orientation.signs 32 0xa094a48390a2a972a062a681a281a081a3616031a62121b092a7a29782b6b165a165a06584b392b3b95381438043a9b165b163b153b1a681b461b261a2616341b431b031a62121b03250a297a1b561b5b16593b484b391b3b9539253a9b165b153b152b150b1ba81b2615261b431b03121b03210)) = box26376_15_gram68_run0 := by decide +kernel

private def box26376_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram68_run0.bind (run row26376Orientation.signs 26 0xa094a48390a2a972a062a681a281a081a3616031a62121b092a7a29782b6b165a165a06584b392b3b95381438043a9b165b163b1))).map Grid.toRows)
private def box26376_15_gram68_run32 : Option (Grid 12) := box26376_15_gram68_run32Rows.map Grid.ofRows
private theorem box26376_15_gram68_run32_eq : (box26376_15_gram68_run0.bind (run row26376Orientation.signs 26 0xa094a48390a2a972a062a681a281a081a3616031a62121b092a7a29782b6b165a165a06584b392b3b95381438043a9b165b163b1)) = box26376_15_gram68_run32 := by decide +kernel

private theorem box26376_15_gram68_run : box26376_15_gram66_right.bind (run row26376Orientation.signs 58 0xa094a48390a2a972a062a681a281a081a3616031a62121b092a7a29782b6b165a165a06584b392b3b95381438043a9b165b163b153b1a681b461b261a2616341b431b031a62121b03250a297a1b561b5b16593b484b391b3b9539253a9b165b153b152b150b1ba81b2615261b431b03121b03210) = box26376_15_gram68_run32 :=
  run_from_eq row26376Orientation.signs 32 26 0xa094a48390a2a972a062a681a281a081a3616031a62121b092a7a29782b6b165a165a06584b392b3b95381438043a9b165b163b153b1a681b461b261a2616341b431b031a62121b03250a297a1b561b5b16593b484b391b3b9539253a9b165b153b152b150b1ba81b2615261b431b03121b03210 box26376_15_gram68_run0_eq (box26376_15_gram68_run32_eq)

def box26376_15_gram68 : Tree 12 := .close 58 0xa094a48390a2a972a062a681a281a081a3616031a62121b092a7a29782b6b165a165a06584b392b3b95381438043a9b165b163b153b1a681b461b261a2616341b431b031a62121b03250a297a1b561b5b16593b484b391b3b9539253a9b165b153b152b150b1ba81b2615261b431b03121b03210
private theorem box26376_15_gram68_checked : box26376_15_gram68.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram66_right = true :=
  Tree.checkToFrom_close_eq box26376_15_gram68_run (by decide +kernel)

def box26376_15_gram66 : Tree 12 := .split 21 0xb26121b0b26121b0b26121b0b26121b0a681b26121b0a6b8a1b5ba81b26121b0814384b391b3b431b031 1 11 (118818422753251) box26376_15_gram67 box26376_15_gram68
private theorem box26376_15_gram66_checked : box26376_15_gram66.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram66_run box26376_15_gram66_left_eq box26376_15_gram66_right_eq box26376_15_gram67_checked box26376_15_gram68_checked

def box26376_15_gram62 : Tree 12 := .split 0 0x0 3 11 (-39189171343597) box26376_15_gram63 box26376_15_gram66
private theorem box26376_15_gram62_checked : box26376_15_gram62.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram62_run box26376_15_gram62_left_eq box26376_15_gram62_right_eq box26376_15_gram63_checked box26376_15_gram66_checked

def box26376_15_gram56 : Tree 12 := .split 22 0xb16565b1b16565b13210b16565b15041b16565b1546163416041a1b561b5a0b5b16586b165b150b1ba81b031 3 11 (-48501970733592) box26376_15_gram57 box26376_15_gram62
theorem box26376_15_gram56_checked : box26376_15_gram56.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram56_run box26376_15_gram56_left_eq box26376_15_gram56_right_eq box26376_15_gram57_checked box26376_15_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
