module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram752_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_0_gram753_run0 : Option (Grid 12) := box27686_0_gram753_run0Rows.map Grid.ofRows
private theorem box27686_0_gram753_run0_eq : (box27686_0_gram752_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_0_gram753_run0 := by decide +kernel

private theorem box27686_0_gram753_run : box27686_0_gram752_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_0_gram753_run0 :=
  box27686_0_gram753_run0_eq

private def box27686_0_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram753_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram753_left : Option (Grid 12) := box27686_0_gram753_leftRows.map Grid.ofRows
private theorem box27686_0_gram753_left_eq : splitChild? row27686Orientation.signs box27686_0_gram753_run0 0 0 1 10 (84995899205686) false = box27686_0_gram753_left := by decide +kernel

private def box27686_0_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram753_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram753_right : Option (Grid 12) := box27686_0_gram753_rightRows.map Grid.ofRows
private theorem box27686_0_gram753_right_eq : splitChild? row27686Orientation.signs box27686_0_gram753_run0 0 0 1 10 (84995899205686) true = box27686_0_gram753_right := by decide +kernel

private def box27686_0_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram753_left.bind (run row27686Orientation.signs 6 0xa287a08770838273807387a1))).map Grid.toRows)
private def box27686_0_gram754_run0 : Option (Grid 12) := box27686_0_gram754_run0Rows.map Grid.ofRows
private theorem box27686_0_gram754_run0_eq : (box27686_0_gram753_left.bind (run row27686Orientation.signs 6 0xa287a08770838273807387a1)) = box27686_0_gram754_run0 := by decide +kernel

private theorem box27686_0_gram754_run : box27686_0_gram753_left.bind (run row27686Orientation.signs 6 0xa287a08770838273807387a1) = box27686_0_gram754_run0 :=
  box27686_0_gram754_run0_eq

private def box27686_0_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram754_run0 0 0 1 7 (-32980851480554) false).map Grid.toRows)
private def box27686_0_gram754_left : Option (Grid 12) := box27686_0_gram754_leftRows.map Grid.ofRows
private theorem box27686_0_gram754_left_eq : splitChild? row27686Orientation.signs box27686_0_gram754_run0 0 0 1 7 (-32980851480554) false = box27686_0_gram754_left := by decide +kernel

private def box27686_0_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram754_run0 0 0 1 7 (-32980851480554) true).map Grid.toRows)
private def box27686_0_gram754_right : Option (Grid 12) := box27686_0_gram754_rightRows.map Grid.ofRows
private theorem box27686_0_gram754_right_eq : splitChild? row27686Orientation.signs box27686_0_gram754_run0 0 0 1 7 (-32980851480554) true = box27686_0_gram754_right := by decide +kernel

private def box27686_0_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram754_left.bind (run row27686Orientation.signs 10 0x8174817387a18490984084a78073a47187317031))).map Grid.toRows)
private def box27686_0_gram755_run0 : Option (Grid 12) := box27686_0_gram755_run0Rows.map Grid.ofRows
private theorem box27686_0_gram755_run0_eq : (box27686_0_gram754_left.bind (run row27686Orientation.signs 10 0x8174817387a18490984084a78073a47187317031)) = box27686_0_gram755_run0 := by decide +kernel

private theorem box27686_0_gram755_run : box27686_0_gram754_left.bind (run row27686Orientation.signs 10 0x8174817387a18490984084a78073a47187317031) = box27686_0_gram755_run0 :=
  box27686_0_gram755_run0_eq

def box27686_0_gram755 : Tree 12 := .close 10 0x8174817387a18490984084a78073a47187317031
private theorem box27686_0_gram755_checked : box27686_0_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram754_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram755_run (by decide +kernel)

private def box27686_0_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram754_right.bind (run row27686Orientation.signs 4 0xa0819230765175a1))).map Grid.toRows)
private def box27686_0_gram756_run0 : Option (Grid 12) := box27686_0_gram756_run0Rows.map Grid.ofRows
private theorem box27686_0_gram756_run0_eq : (box27686_0_gram754_right.bind (run row27686Orientation.signs 4 0xa0819230765175a1)) = box27686_0_gram756_run0 := by decide +kernel

private theorem box27686_0_gram756_run : box27686_0_gram754_right.bind (run row27686Orientation.signs 4 0xa0819230765175a1) = box27686_0_gram756_run0 :=
  box27686_0_gram756_run0_eq

private def box27686_0_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram756_run0 0 0 3 7 (118875495783396) false).map Grid.toRows)
private def box27686_0_gram756_left : Option (Grid 12) := box27686_0_gram756_leftRows.map Grid.ofRows
private theorem box27686_0_gram756_left_eq : splitChild? row27686Orientation.signs box27686_0_gram756_run0 0 0 3 7 (118875495783396) false = box27686_0_gram756_left := by decide +kernel

private def box27686_0_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram756_run0 0 0 3 7 (118875495783396) true).map Grid.toRows)
private def box27686_0_gram756_right : Option (Grid 12) := box27686_0_gram756_rightRows.map Grid.ofRows
private theorem box27686_0_gram756_right_eq : splitChild? row27686Orientation.signs box27686_0_gram756_run0 0 0 3 7 (118875495783396) true = box27686_0_gram756_right := by decide +kernel

private def box27686_0_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram756_left.bind (run row27686Orientation.signs 7 0x8173217391803270983080737031))).map Grid.toRows)
private def box27686_0_gram757_run0 : Option (Grid 12) := box27686_0_gram757_run0Rows.map Grid.ofRows
private theorem box27686_0_gram757_run0_eq : (box27686_0_gram756_left.bind (run row27686Orientation.signs 7 0x8173217391803270983080737031)) = box27686_0_gram757_run0 := by decide +kernel

private theorem box27686_0_gram757_run : box27686_0_gram756_left.bind (run row27686Orientation.signs 7 0x8173217391803270983080737031) = box27686_0_gram757_run0 :=
  box27686_0_gram757_run0_eq

private def box27686_0_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram757_run0 0 0 1 10 (73098229017056) false).map Grid.toRows)
private def box27686_0_gram757_left : Option (Grid 12) := box27686_0_gram757_leftRows.map Grid.ofRows
private theorem box27686_0_gram757_left_eq : splitChild? row27686Orientation.signs box27686_0_gram757_run0 0 0 1 10 (73098229017056) false = box27686_0_gram757_left := by decide +kernel

private def box27686_0_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram757_run0 0 0 1 10 (73098229017056) true).map Grid.toRows)
private def box27686_0_gram757_right : Option (Grid 12) := box27686_0_gram757_rightRows.map Grid.ofRows
private theorem box27686_0_gram757_right_eq : splitChild? row27686Orientation.signs box27686_0_gram757_run0 0 0 1 10 (73098229017056) true = box27686_0_gram757_right := by decide +kernel

private def box27686_0_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram757_left.bind (run row27686Orientation.signs 32 0xb193b183637192a084906320b39861a5a685a974978398319031439032708640a0814081918381738073607287a185a184a170817651645184909830a983b783857384738173807387a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_0_gram758_run0 : Option (Grid 12) := box27686_0_gram758_run0Rows.map Grid.ofRows
private theorem box27686_0_gram758_run0_eq : (box27686_0_gram757_left.bind (run row27686Orientation.signs 32 0xb193b183637192a084906320b39861a5a685a974978398319031439032708640a0814081918381738073607287a185a184a170817651645184909830a983b783857384738173807387a175a154a1a471a371a271)) = box27686_0_gram758_run0 := by decide +kernel

private def box27686_0_gram758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram758_run0.bind (run row27686Orientation.signs 10 0xb193b183637192a084906320b39861a5a685a974))).map Grid.toRows)
private def box27686_0_gram758_run32 : Option (Grid 12) := box27686_0_gram758_run32Rows.map Grid.ofRows
private theorem box27686_0_gram758_run32_eq : (box27686_0_gram758_run0.bind (run row27686Orientation.signs 10 0xb193b183637192a084906320b39861a5a685a974)) = box27686_0_gram758_run32 := by decide +kernel

private theorem box27686_0_gram758_run : box27686_0_gram757_left.bind (run row27686Orientation.signs 42 0xb193b183637192a084906320b39861a5a685a974978398319031439032708640a0814081918381738073607287a185a184a170817651645184909830a983b783857384738173807387a175a154a1a471a371a271) = box27686_0_gram758_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb193b183637192a084906320b39861a5a685a974978398319031439032708640a0814081918381738073607287a185a184a170817651645184909830a983b783857384738173807387a175a154a1a471a371a271 box27686_0_gram758_run0_eq (box27686_0_gram758_run32_eq)

private def box27686_0_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram758_run32 0 0 1 7 (-23295364777232) false).map Grid.toRows)
private def box27686_0_gram758_left : Option (Grid 12) := box27686_0_gram758_leftRows.map Grid.ofRows
private theorem box27686_0_gram758_left_eq : splitChild? row27686Orientation.signs box27686_0_gram758_run32 0 0 1 7 (-23295364777232) false = box27686_0_gram758_left := by decide +kernel

private def box27686_0_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram758_run32 0 0 1 7 (-23295364777232) true).map Grid.toRows)
private def box27686_0_gram758_right : Option (Grid 12) := box27686_0_gram758_rightRows.map Grid.ofRows
private theorem box27686_0_gram758_right_eq : splitChild? row27686Orientation.signs box27686_0_gram758_run32 0 0 1 7 (-23295364777232) true = box27686_0_gram758_right := by decide +kernel

private def box27686_0_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram758_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471))).map Grid.toRows)
private def box27686_0_gram759_run0 : Option (Grid 12) := box27686_0_gram759_run0Rows.map Grid.ofRows
private theorem box27686_0_gram759_run0_eq : (box27686_0_gram758_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471)) = box27686_0_gram759_run0 := by decide +kernel

private theorem box27686_0_gram759_run : box27686_0_gram758_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471) = box27686_0_gram759_run0 :=
  box27686_0_gram759_run0_eq

def box27686_0_gram759 : Tree 12 := .close 5 0x8174817387a184a1a471
private theorem box27686_0_gram759_checked : box27686_0_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram758_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram759_run (by decide +kernel)

private def box27686_0_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram758_right.bind (run row27686Orientation.signs 32 0x216561a26182a632a2718271527121806370762086b963b960a996b8b398218782b6a68576859672857192a0327098408640b29764a5a974a9839783a07380736453607287a175a184a1b781a4715471a37153714371765197317031))).map Grid.toRows)
private def box27686_0_gram760_run0 : Option (Grid 12) := box27686_0_gram760_run0Rows.map Grid.ofRows
private theorem box27686_0_gram760_run0_eq : (box27686_0_gram758_right.bind (run row27686Orientation.signs 32 0x216561a26182a632a2718271527121806370762086b963b960a996b8b398218782b6a68576859672857192a0327098408640b29764a5a974a9839783a07380736453607287a175a184a1b781a4715471a37153714371765197317031)) = box27686_0_gram760_run0 := by decide +kernel

private def box27686_0_gram760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram760_run0.bind (run row27686Orientation.signs 14 0x216561a26182a632a2718271527121806370762086b963b960a996b8))).map Grid.toRows)
private def box27686_0_gram760_run32 : Option (Grid 12) := box27686_0_gram760_run32Rows.map Grid.ofRows
private theorem box27686_0_gram760_run32_eq : (box27686_0_gram760_run0.bind (run row27686Orientation.signs 14 0x216561a26182a632a2718271527121806370762086b963b960a996b8)) = box27686_0_gram760_run32 := by decide +kernel

private theorem box27686_0_gram760_run : box27686_0_gram758_right.bind (run row27686Orientation.signs 46 0x216561a26182a632a2718271527121806370762086b963b960a996b8b398218782b6a68576859672857192a0327098408640b29764a5a974a9839783a07380736453607287a175a184a1b781a4715471a37153714371765197317031) = box27686_0_gram760_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x216561a26182a632a2718271527121806370762086b963b960a996b8b398218782b6a68576859672857192a0327098408640b29764a5a974a9839783a07380736453607287a175a184a1b781a4715471a37153714371765197317031 box27686_0_gram760_run0_eq (box27686_0_gram760_run32_eq)

def box27686_0_gram760 : Tree 12 := .close 46 0x216561a26182a632a2718271527121806370762086b963b960a996b8b398218782b6a68576859672857192a0327098408640b29764a5a974a9839783a07380736453607287a175a184a1b781a4715471a37153714371765197317031
private theorem box27686_0_gram760_checked : box27686_0_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram758_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram760_run (by decide +kernel)

def box27686_0_gram758 : Tree 12 := .split 42 0xb193b183637192a084906320b39861a5a685a974978398319031439032708640a0814081918381738073607287a185a184a170817651645184909830a983b783857384738173807387a175a154a1a471a371a271 1 7 (-23295364777232) box27686_0_gram759 box27686_0_gram760
private theorem box27686_0_gram758_checked : box27686_0_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram757_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram758_run box27686_0_gram758_left_eq box27686_0_gram758_right_eq box27686_0_gram759_checked box27686_0_gram760_checked

private def box27686_0_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram757_right.bind (run row27686Orientation.signs 14 0x91838473817340518490918098308073507387a175a154a1a081a471))).map Grid.toRows)
private def box27686_0_gram761_run0 : Option (Grid 12) := box27686_0_gram761_run0Rows.map Grid.ofRows
private theorem box27686_0_gram761_run0_eq : (box27686_0_gram757_right.bind (run row27686Orientation.signs 14 0x91838473817340518490918098308073507387a175a154a1a081a471)) = box27686_0_gram761_run0 := by decide +kernel

private theorem box27686_0_gram761_run : box27686_0_gram757_right.bind (run row27686Orientation.signs 14 0x91838473817340518490918098308073507387a175a154a1a081a471) = box27686_0_gram761_run0 :=
  box27686_0_gram761_run0_eq

private def box27686_0_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram761_run0 0 0 1 7 (-23295364777232) false).map Grid.toRows)
private def box27686_0_gram761_left : Option (Grid 12) := box27686_0_gram761_leftRows.map Grid.ofRows
private theorem box27686_0_gram761_left_eq : splitChild? row27686Orientation.signs box27686_0_gram761_run0 0 0 1 7 (-23295364777232) false = box27686_0_gram761_left := by decide +kernel

private def box27686_0_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram761_run0 0 0 1 7 (-23295364777232) true).map Grid.toRows)
private def box27686_0_gram761_right : Option (Grid 12) := box27686_0_gram761_rightRows.map Grid.ofRows
private theorem box27686_0_gram761_right_eq : splitChild? row27686Orientation.signs box27686_0_gram761_run0 0 0 1 7 (-23295364777232) true = box27686_0_gram761_right := by decide +kernel

private def box27686_0_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram761_left.bind (run row27686Orientation.signs 32 0x6431648061806370864086b976b960a9b79861a5b785a685b7839783807364539843b792769296726472607287a154a142a1a48170814081857184714371a2717651a94197418741854192a021a08490632043a7a9749174a983978391838173a0738073607287a175a184a19871a4715471a3716371a27197417031))).map Grid.toRows)
private def box27686_0_gram762_run0 : Option (Grid 12) := box27686_0_gram762_run0Rows.map Grid.ofRows
private theorem box27686_0_gram762_run0_eq : (box27686_0_gram761_left.bind (run row27686Orientation.signs 32 0x6431648061806370864086b976b960a9b79861a5b785a685b7839783807364539843b792769296726472607287a154a142a1a48170814081857184714371a2717651a94197418741854192a021a08490632043a7a9749174a983978391838173a0738073607287a175a184a19871a4715471a3716371a27197417031)) = box27686_0_gram762_run0 := by decide +kernel

private def box27686_0_gram762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram762_run0.bind (run row27686Orientation.signs 30 0x6431648061806370864086b976b960a9b79861a5b785a685b7839783807364539843b792769296726472607287a154a142a1a4817081408185718471))).map Grid.toRows)
private def box27686_0_gram762_run32 : Option (Grid 12) := box27686_0_gram762_run32Rows.map Grid.ofRows
private theorem box27686_0_gram762_run32_eq : (box27686_0_gram762_run0.bind (run row27686Orientation.signs 30 0x6431648061806370864086b976b960a9b79861a5b785a685b7839783807364539843b792769296726472607287a154a142a1a4817081408185718471)) = box27686_0_gram762_run32 := by decide +kernel

private theorem box27686_0_gram762_run : box27686_0_gram761_left.bind (run row27686Orientation.signs 62 0x6431648061806370864086b976b960a9b79861a5b785a685b7839783807364539843b792769296726472607287a154a142a1a48170814081857184714371a2717651a94197418741854192a021a08490632043a7a9749174a983978391838173a0738073607287a175a184a19871a4715471a3716371a27197417031) = box27686_0_gram762_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x6431648061806370864086b976b960a9b79861a5b785a685b7839783807364539843b792769296726472607287a154a142a1a48170814081857184714371a2717651a94197418741854192a021a08490632043a7a9749174a983978391838173a0738073607287a175a184a19871a4715471a3716371a27197417031 box27686_0_gram762_run0_eq (box27686_0_gram762_run32_eq)

def box27686_0_gram762 : Tree 12 := .close 62 0x6431648061806370864086b976b960a9b79861a5b785a685b7839783807364539843b792769296726472607287a154a142a1a48170814081857184714371a2717651a94197418741854192a021a08490632043a7a9749174a983978391838173a0738073607287a175a184a19871a4715471a3716371a27197417031
private theorem box27686_0_gram762_checked : box27686_0_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram761_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram762_run (by decide +kernel)

private def box27686_0_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram761_right.bind (run row27686Orientation.signs 32 0x649096806480864086b99672607264a57685a69086b960a996b89840864086b996b8645396726072405192a0984086406320a97464537692607297837692967250a1405192a043909840632096b8a97497839753a072607250a16371a2717651405195419840864021a764a561a5a685217350736453a07250a1857154715371a2714051503121a0327086406320a983a073807350736453a072607287a175a184a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_0_gram763_run0 : Option (Grid 12) := box27686_0_gram763_run0Rows.map Grid.ofRows
private theorem box27686_0_gram763_run0_eq : (box27686_0_gram761_right.bind (run row27686Orientation.signs 32 0x649096806480864086b99672607264a57685a69086b960a996b89840864086b996b8645396726072405192a0984086406320a97464537692607297837692967250a1405192a043909840632096b8a97497839753a072607250a16371a2717651405195419840864021a764a561a5a685217350736453a07250a1857154715371a2714051503121a0327086406320a983a073807350736453a072607287a175a184a1a4715471a371637153714371a2717031)) = box27686_0_gram763_run0 := by decide +kernel

private def box27686_0_gram763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram763_run0.bind (run row27686Orientation.signs 32 0x649096806480864086b99672607264a57685a69086b960a996b89840864086b996b8645396726072405192a0984086406320a97464537692607297837692967250a1405192a043909840632096b8a97497839753a072607250a16371a2717651405195419840864021a764a561a5a6852173))).map Grid.toRows)
private def box27686_0_gram763_run32 : Option (Grid 12) := box27686_0_gram763_run32Rows.map Grid.ofRows
private theorem box27686_0_gram763_run32_eq : (box27686_0_gram763_run0.bind (run row27686Orientation.signs 32 0x649096806480864086b99672607264a57685a69086b960a996b89840864086b996b8645396726072405192a0984086406320a97464537692607297837692967250a1405192a043909840632096b8a97497839753a072607250a16371a2717651405195419840864021a764a561a5a6852173)) = box27686_0_gram763_run32 := by decide +kernel

private def box27686_0_gram763_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram763_run32.bind (run row27686Orientation.signs 25 0x649096806480864086b99672607264a57685a69086b960a996b89840864086b996b8645396726072405192a0984086406320))).map Grid.toRows)
private def box27686_0_gram763_run64 : Option (Grid 12) := box27686_0_gram763_run64Rows.map Grid.ofRows
private theorem box27686_0_gram763_run64_eq : (box27686_0_gram763_run32.bind (run row27686Orientation.signs 25 0x649096806480864086b99672607264a57685a69086b960a996b89840864086b996b8645396726072405192a0984086406320)) = box27686_0_gram763_run64 := by decide +kernel

private theorem box27686_0_gram763_run : box27686_0_gram761_right.bind (run row27686Orientation.signs 89 0x649096806480864086b99672607264a57685a69086b960a996b89840864086b996b8645396726072405192a0984086406320a97464537692607297837692967250a1405192a043909840632096b8a97497839753a072607250a16371a2717651405195419840864021a764a561a5a685217350736453a07250a1857154715371a2714051503121a0327086406320a983a073807350736453a072607287a175a184a1a4715471a371637153714371a2717031) = box27686_0_gram763_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x649096806480864086b99672607264a57685a69086b960a996b89840864086b996b8645396726072405192a0984086406320a97464537692607297837692967250a1405192a043909840632096b8a97497839753a072607250a16371a2717651405195419840864021a764a561a5a685217350736453a07250a1857154715371a2714051503121a0327086406320a983a073807350736453a072607287a175a184a1a4715471a371637153714371a2717031 box27686_0_gram763_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x649096806480864086b99672607264a57685a69086b960a996b89840864086b996b8645396726072405192a0984086406320a97464537692607297837692967250a1405192a043909840632096b8a97497839753a072607250a16371a2717651405195419840864021a764a561a5a6852173 box27686_0_gram763_run32_eq (box27686_0_gram763_run64_eq))

def box27686_0_gram763 : Tree 12 := .close 89 0x649096806480864086b99672607264a57685a69086b960a996b89840864086b996b8645396726072405192a0984086406320a97464537692607297837692967250a1405192a043909840632096b8a97497839753a072607250a16371a2717651405195419840864021a764a561a5a685217350736453a07250a1857154715371a2714051503121a0327086406320a983a073807350736453a072607287a175a184a1a4715471a371637153714371a2717031
private theorem box27686_0_gram763_checked : box27686_0_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram761_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram763_run (by decide +kernel)

def box27686_0_gram761 : Tree 12 := .split 14 0x91838473817340518490918098308073507387a175a154a1a081a471 1 7 (-23295364777232) box27686_0_gram762 box27686_0_gram763
private theorem box27686_0_gram761_checked : box27686_0_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram757_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram761_run box27686_0_gram761_left_eq box27686_0_gram761_right_eq box27686_0_gram762_checked box27686_0_gram763_checked

def box27686_0_gram757 : Tree 12 := .split 7 0x8173217391803270983080737031 1 10 (73098229017056) box27686_0_gram758 box27686_0_gram761
private theorem box27686_0_gram757_checked : box27686_0_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram756_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram757_run box27686_0_gram757_left_eq box27686_0_gram757_right_eq box27686_0_gram758_checked box27686_0_gram761_checked

private def box27686_0_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram756_right.bind (run row27686Orientation.signs 32 0xb7814081b1978473b78143906320b183217392a0a9803270b398a08170814081a9718571a271983197319031b197b78397839183847381732173807387a1708198318490a98032709830b3a8b0a88173807391436072a3716371437187317031))).map Grid.toRows)
private def box27686_0_gram764_run0 : Option (Grid 12) := box27686_0_gram764_run0Rows.map Grid.ofRows
private theorem box27686_0_gram764_run0_eq : (box27686_0_gram756_right.bind (run row27686Orientation.signs 32 0xb7814081b1978473b78143906320b183217392a0a9803270b398a08170814081a9718571a271983197319031b197b78397839183847381732173807387a1708198318490a98032709830b3a8b0a88173807391436072a3716371437187317031)) = box27686_0_gram764_run0 := by decide +kernel

private def box27686_0_gram764_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram764_run0.bind (run row27686Orientation.signs 16 0xb7814081b1978473b78143906320b183217392a0a9803270b398a08170814081))).map Grid.toRows)
private def box27686_0_gram764_run32 : Option (Grid 12) := box27686_0_gram764_run32Rows.map Grid.ofRows
private theorem box27686_0_gram764_run32_eq : (box27686_0_gram764_run0.bind (run row27686Orientation.signs 16 0xb7814081b1978473b78143906320b183217392a0a9803270b398a08170814081)) = box27686_0_gram764_run32 := by decide +kernel

private theorem box27686_0_gram764_run : box27686_0_gram756_right.bind (run row27686Orientation.signs 48 0xb7814081b1978473b78143906320b183217392a0a9803270b398a08170814081a9718571a271983197319031b197b78397839183847381732173807387a1708198318490a98032709830b3a8b0a88173807391436072a3716371437187317031) = box27686_0_gram764_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb7814081b1978473b78143906320b183217392a0a9803270b398a08170814081a9718571a271983197319031b197b78397839183847381732173807387a1708198318490a98032709830b3a8b0a88173807391436072a3716371437187317031 box27686_0_gram764_run0_eq (box27686_0_gram764_run32_eq)

private def box27686_0_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram764_run32 0 0 1 10 (73098229017056) false).map Grid.toRows)
private def box27686_0_gram764_left : Option (Grid 12) := box27686_0_gram764_leftRows.map Grid.ofRows
private theorem box27686_0_gram764_left_eq : splitChild? row27686Orientation.signs box27686_0_gram764_run32 0 0 1 10 (73098229017056) false = box27686_0_gram764_left := by decide +kernel

private def box27686_0_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram764_run32 0 0 1 10 (73098229017056) true).map Grid.toRows)
private def box27686_0_gram764_right : Option (Grid 12) := box27686_0_gram764_rightRows.map Grid.ofRows
private theorem box27686_0_gram764_right_eq : splitChild? row27686Orientation.signs box27686_0_gram764_run32 0 0 1 10 (73098229017056) true = box27686_0_gram764_right := by decide +kernel

private def box27686_0_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram764_left.bind (run row27686Orientation.signs 32 0x763263717680618063703270762086b976b960a996b861a5a685a98397839672607287a185a1b781a381a0817081a971765198319731803192a0a9808640b197a387918381738073645387a175a184a154a1a481a081a971a471a2718490))).map Grid.toRows)
private def box27686_0_gram765_run0 : Option (Grid 12) := box27686_0_gram765_run0Rows.map Grid.ofRows
private theorem box27686_0_gram765_run0_eq : (box27686_0_gram764_left.bind (run row27686Orientation.signs 32 0x763263717680618063703270762086b976b960a996b861a5a685a98397839672607287a185a1b781a381a0817081a971765198319731803192a0a9808640b197a387918381738073645387a175a184a154a1a481a081a971a471a2718490)) = box27686_0_gram765_run0 := by decide +kernel

private def box27686_0_gram765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram765_run0.bind (run row27686Orientation.signs 15 0x763263717680618063703270762086b976b960a996b861a5a685a9839783))).map Grid.toRows)
private def box27686_0_gram765_run32 : Option (Grid 12) := box27686_0_gram765_run32Rows.map Grid.ofRows
private theorem box27686_0_gram765_run32_eq : (box27686_0_gram765_run0.bind (run row27686Orientation.signs 15 0x763263717680618063703270762086b976b960a996b861a5a685a9839783)) = box27686_0_gram765_run32 := by decide +kernel

private theorem box27686_0_gram765_run : box27686_0_gram764_left.bind (run row27686Orientation.signs 47 0x763263717680618063703270762086b976b960a996b861a5a685a98397839672607287a185a1b781a381a0817081a971765198319731803192a0a9808640b197a387918381738073645387a175a184a154a1a481a081a971a471a2718490) = box27686_0_gram765_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x763263717680618063703270762086b976b960a996b861a5a685a98397839672607287a185a1b781a381a0817081a971765198319731803192a0a9808640b197a387918381738073645387a175a184a154a1a481a081a971a471a2718490 box27686_0_gram765_run0_eq (box27686_0_gram765_run32_eq)

def box27686_0_gram765 : Tree 12 := .close 47 0x763263717680618063703270762086b976b960a996b861a5a685a98397839672607287a185a1b781a381a0817081a971765198319731803192a0a9808640b197a387918381738073645387a175a184a154a1a481a081a971a471a2718490
private theorem box27686_0_gram765_checked : box27686_0_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram764_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram765_run (by decide +kernel)

private def box27686_0_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram764_right.bind (run row27686Orientation.signs 32 0x621060b990b8b09896b761a5a685b79276929672b0726072b781b271765198319731903192a021a086b976b9b297b19761a5a6859783918381738073b792967287a185a1b781a0817081a971a2719831973192a021a0a9808640b297b1979783918381738073645387a175a184a154a1a481a081a971a471a2718490))).map Grid.toRows)
private def box27686_0_gram766_run0 : Option (Grid 12) := box27686_0_gram766_run0Rows.map Grid.ofRows
private theorem box27686_0_gram766_run0_eq : (box27686_0_gram764_right.bind (run row27686Orientation.signs 32 0x621060b990b8b09896b761a5a685b79276929672b0726072b781b271765198319731903192a021a086b976b9b297b19761a5a6859783918381738073b792967287a185a1b781a0817081a971a2719831973192a021a0a9808640b297b1979783918381738073645387a175a184a154a1a481a081a971a471a2718490)) = box27686_0_gram766_run0 := by decide +kernel

private def box27686_0_gram766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram766_run0.bind (run row27686Orientation.signs 30 0x621060b990b8b09896b761a5a685b79276929672b0726072b781b271765198319731903192a021a086b976b9b297b19761a5a6859783918381738073))).map Grid.toRows)
private def box27686_0_gram766_run32 : Option (Grid 12) := box27686_0_gram766_run32Rows.map Grid.ofRows
private theorem box27686_0_gram766_run32_eq : (box27686_0_gram766_run0.bind (run row27686Orientation.signs 30 0x621060b990b8b09896b761a5a685b79276929672b0726072b781b271765198319731903192a021a086b976b9b297b19761a5a6859783918381738073)) = box27686_0_gram766_run32 := by decide +kernel

private theorem box27686_0_gram766_run : box27686_0_gram764_right.bind (run row27686Orientation.signs 62 0x621060b990b8b09896b761a5a685b79276929672b0726072b781b271765198319731903192a021a086b976b9b297b19761a5a6859783918381738073b792967287a185a1b781a0817081a971a2719831973192a021a0a9808640b297b1979783918381738073645387a175a184a154a1a481a081a971a471a2718490) = box27686_0_gram766_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x621060b990b8b09896b761a5a685b79276929672b0726072b781b271765198319731903192a021a086b976b9b297b19761a5a6859783918381738073b792967287a185a1b781a0817081a971a2719831973192a021a0a9808640b297b1979783918381738073645387a175a184a154a1a481a081a971a471a2718490 box27686_0_gram766_run0_eq (box27686_0_gram766_run32_eq)

def box27686_0_gram766 : Tree 12 := .close 62 0x621060b990b8b09896b761a5a685b79276929672b0726072b781b271765198319731903192a021a086b976b9b297b19761a5a6859783918381738073b792967287a185a1b781a0817081a971a2719831973192a021a0a9808640b297b1979783918381738073645387a175a184a154a1a481a081a971a471a2718490
private theorem box27686_0_gram766_checked : box27686_0_gram766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram764_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram766_run (by decide +kernel)

def box27686_0_gram764 : Tree 12 := .split 48 0xb7814081b1978473b78143906320b183217392a0a9803270b398a08170814081a9718571a271983197319031b197b78397839183847381732173807387a1708198318490a98032709830b3a8b0a88173807391436072a3716371437187317031 1 10 (73098229017056) box27686_0_gram765 box27686_0_gram766
private theorem box27686_0_gram764_checked : box27686_0_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram756_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram764_run box27686_0_gram764_left_eq box27686_0_gram764_right_eq box27686_0_gram765_checked box27686_0_gram766_checked

def box27686_0_gram756 : Tree 12 := .split 4 0xa0819230765175a1 3 7 (118875495783396) box27686_0_gram757 box27686_0_gram764
private theorem box27686_0_gram756_checked : box27686_0_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram754_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram756_run box27686_0_gram756_left_eq box27686_0_gram756_right_eq box27686_0_gram757_checked box27686_0_gram764_checked

def box27686_0_gram754 : Tree 12 := .split 6 0xa287a08770838273807387a1 1 7 (-32980851480554) box27686_0_gram755 box27686_0_gram756
private theorem box27686_0_gram754_checked : box27686_0_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram753_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram754_run box27686_0_gram754_left_eq box27686_0_gram754_right_eq box27686_0_gram755_checked box27686_0_gram756_checked

private def box27686_0_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram753_right.bind (run row27686Orientation.signs 4 0x84909830807387a1))).map Grid.toRows)
private def box27686_0_gram767_run0 : Option (Grid 12) := box27686_0_gram767_run0Rows.map Grid.ofRows
private theorem box27686_0_gram767_run0_eq : (box27686_0_gram753_right.bind (run row27686Orientation.signs 4 0x84909830807387a1)) = box27686_0_gram767_run0 := by decide +kernel

private theorem box27686_0_gram767_run : box27686_0_gram753_right.bind (run row27686Orientation.signs 4 0x84909830807387a1) = box27686_0_gram767_run0 :=
  box27686_0_gram767_run0_eq

private def box27686_0_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram767_run0 0 0 1 7 (-32980851480554) false).map Grid.toRows)
private def box27686_0_gram767_left : Option (Grid 12) := box27686_0_gram767_leftRows.map Grid.ofRows
private theorem box27686_0_gram767_left_eq : splitChild? row27686Orientation.signs box27686_0_gram767_run0 0 0 1 7 (-32980851480554) false = box27686_0_gram767_left := by decide +kernel

private def box27686_0_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram767_run0 0 0 1 7 (-32980851480554) true).map Grid.toRows)
private def box27686_0_gram767_right : Option (Grid 12) := box27686_0_gram767_rightRows.map Grid.ofRows
private theorem box27686_0_gram767_right_eq : splitChild? row27686Orientation.signs box27686_0_gram767_run0 0 0 1 7 (-32980851480554) true = box27686_0_gram767_right := by decide +kernel

private def box27686_0_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram767_left.bind (run row27686Orientation.signs 32 0xa187a184817487a1a471847187318490a4809840a0877184708481748173807387a1a081408184718741849081938173807387a1408184718741849098409174819397838173807387a14081a05187418490917481939783917380734081847187418490984091749783817387a184a14081984084a781738073507387a175a1a47187317031))).map Grid.toRows)
private def box27686_0_gram768_run0 : Option (Grid 12) := box27686_0_gram768_run0Rows.map Grid.ofRows
private theorem box27686_0_gram768_run0_eq : (box27686_0_gram767_left.bind (run row27686Orientation.signs 32 0xa187a184817487a1a471847187318490a4809840a0877184708481748173807387a1a081408184718741849081938173807387a1408184718741849098409174819397838173807387a14081a05187418490917481939783917380734081847187418490984091749783817387a184a14081984084a781738073507387a175a1a47187317031)) = box27686_0_gram768_run0 := by decide +kernel

private def box27686_0_gram768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram768_run0.bind (run row27686Orientation.signs 32 0xa187a184817487a1a471847187318490a4809840a0877184708481748173807387a1a081408184718741849081938173807387a1408184718741849098409174819397838173))).map Grid.toRows)
private def box27686_0_gram768_run32 : Option (Grid 12) := box27686_0_gram768_run32Rows.map Grid.ofRows
private theorem box27686_0_gram768_run32_eq : (box27686_0_gram768_run0.bind (run row27686Orientation.signs 32 0xa187a184817487a1a471847187318490a4809840a0877184708481748173807387a1a081408184718741849081938173807387a1408184718741849098409174819397838173)) = box27686_0_gram768_run32 := by decide +kernel

private def box27686_0_gram768_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram768_run32.bind (run row27686Orientation.signs 3 0xa187a1848174))).map Grid.toRows)
private def box27686_0_gram768_run64 : Option (Grid 12) := box27686_0_gram768_run64Rows.map Grid.ofRows
private theorem box27686_0_gram768_run64_eq : (box27686_0_gram768_run32.bind (run row27686Orientation.signs 3 0xa187a1848174)) = box27686_0_gram768_run64 := by decide +kernel

private theorem box27686_0_gram768_run : box27686_0_gram767_left.bind (run row27686Orientation.signs 67 0xa187a184817487a1a471847187318490a4809840a0877184708481748173807387a1a081408184718741849081938173807387a1408184718741849098409174819397838173807387a14081a05187418490917481939783917380734081847187418490984091749783817387a184a14081984084a781738073507387a175a1a47187317031) = box27686_0_gram768_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0xa187a184817487a1a471847187318490a4809840a0877184708481748173807387a1a081408184718741849081938173807387a1408184718741849098409174819397838173807387a14081a05187418490917481939783917380734081847187418490984091749783817387a184a14081984084a781738073507387a175a1a47187317031 box27686_0_gram768_run0_eq (run_from_eq row27686Orientation.signs 32 3 0xa187a184817487a1a471847187318490a4809840a0877184708481748173807387a1a081408184718741849081938173807387a1408184718741849098409174819397838173 box27686_0_gram768_run32_eq (box27686_0_gram768_run64_eq))

def box27686_0_gram768 : Tree 12 := .close 67 0xa187a184817487a1a471847187318490a4809840a0877184708481748173807387a1a081408184718741849081938173807387a1408184718741849098409174819397838173807387a14081a05187418490917481939783917380734081847187418490984091749783817387a184a14081984084a781738073507387a175a1a47187317031
private theorem box27686_0_gram768_checked : box27686_0_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram767_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram768_run (by decide +kernel)

private def box27686_0_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram767_right.bind (run row27686Orientation.signs 5 0x3270a27375a1a3717031))).map Grid.toRows)
private def box27686_0_gram769_run0 : Option (Grid 12) := box27686_0_gram769_run0Rows.map Grid.ofRows
private theorem box27686_0_gram769_run0_eq : (box27686_0_gram767_right.bind (run row27686Orientation.signs 5 0x3270a27375a1a3717031)) = box27686_0_gram769_run0 := by decide +kernel

private theorem box27686_0_gram769_run : box27686_0_gram767_right.bind (run row27686Orientation.signs 5 0x3270a27375a1a3717031) = box27686_0_gram769_run0 :=
  box27686_0_gram769_run0_eq

private def box27686_0_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram769_run0 0 0 3 7 (118875495783396) false).map Grid.toRows)
private def box27686_0_gram769_left : Option (Grid 12) := box27686_0_gram769_leftRows.map Grid.ofRows
private theorem box27686_0_gram769_left_eq : splitChild? row27686Orientation.signs box27686_0_gram769_run0 0 0 3 7 (118875495783396) false = box27686_0_gram769_left := by decide +kernel

private def box27686_0_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram769_run0 0 0 3 7 (118875495783396) true).map Grid.toRows)
private def box27686_0_gram769_right : Option (Grid 12) := box27686_0_gram769_rightRows.map Grid.ofRows
private theorem box27686_0_gram769_right_eq : splitChild? row27686Orientation.signs box27686_0_gram769_run0 0 0 3 7 (118875495783396) true = box27686_0_gram769_right := by decide +kernel

private def box27686_0_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram769_left.bind (run row27686Orientation.signs 4 0x2173327092307031))).map Grid.toRows)
private def box27686_0_gram770_run0 : Option (Grid 12) := box27686_0_gram770_run0Rows.map Grid.ofRows
private theorem box27686_0_gram770_run0_eq : (box27686_0_gram769_left.bind (run row27686Orientation.signs 4 0x2173327092307031)) = box27686_0_gram770_run0 := by decide +kernel

private theorem box27686_0_gram770_run : box27686_0_gram769_left.bind (run row27686Orientation.signs 4 0x2173327092307031) = box27686_0_gram770_run0 :=
  box27686_0_gram770_run0_eq

private def box27686_0_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram770_run0 0 0 1 10 (96893569394315) false).map Grid.toRows)
private def box27686_0_gram770_left : Option (Grid 12) := box27686_0_gram770_leftRows.map Grid.ofRows
private theorem box27686_0_gram770_left_eq : splitChild? row27686Orientation.signs box27686_0_gram770_run0 0 0 1 10 (96893569394315) false = box27686_0_gram770_left := by decide +kernel

private def box27686_0_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram770_run0 0 0 1 10 (96893569394315) true).map Grid.toRows)
private def box27686_0_gram770_right : Option (Grid 12) := box27686_0_gram770_rightRows.map Grid.ofRows
private theorem box27686_0_gram770_right_eq : splitChild? row27686Orientation.signs box27686_0_gram770_run0 0 0 1 10 (96893569394315) true = box27686_0_gram770_right := by decide +kernel

private def box27686_0_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram770_left.bind (run row27686Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box27686_0_gram771_run0 : Option (Grid 12) := box27686_0_gram771_run0Rows.map Grid.ofRows
private theorem box27686_0_gram771_run0_eq : (box27686_0_gram770_left.bind (run row27686Orientation.signs 2 0x817387a1)) = box27686_0_gram771_run0 := by decide +kernel

private theorem box27686_0_gram771_run : box27686_0_gram770_left.bind (run row27686Orientation.signs 2 0x817387a1) = box27686_0_gram771_run0 :=
  box27686_0_gram771_run0_eq

private def box27686_0_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram771_run0 0 0 1 7 (-23295364777232) false).map Grid.toRows)
private def box27686_0_gram771_left : Option (Grid 12) := box27686_0_gram771_leftRows.map Grid.ofRows
private theorem box27686_0_gram771_left_eq : splitChild? row27686Orientation.signs box27686_0_gram771_run0 0 0 1 7 (-23295364777232) false = box27686_0_gram771_left := by decide +kernel

private def box27686_0_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram771_run0 0 0 1 7 (-23295364777232) true).map Grid.toRows)
private def box27686_0_gram771_right : Option (Grid 12) := box27686_0_gram771_rightRows.map Grid.ofRows
private theorem box27686_0_gram771_right_eq : splitChild? row27686Orientation.signs box27686_0_gram771_run0 0 0 1 7 (-23295364777232) true = box27686_0_gram771_right := by decide +kernel

private def box27686_0_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram771_left.bind (run row27686Orientation.signs 32 0x8160615086b960a996b861a5a68581939672857185419731503192a08490a980a9409840864091749783807364536472607287a142a150a140818471547153714371a271765184a021a084909840632084a78173a07380735073a072607287a175a1a471a3716371a2717031))).map Grid.toRows)
private def box27686_0_gram772_run0 : Option (Grid 12) := box27686_0_gram772_run0Rows.map Grid.ofRows
private theorem box27686_0_gram772_run0_eq : (box27686_0_gram771_left.bind (run row27686Orientation.signs 32 0x8160615086b960a996b861a5a68581939672857185419731503192a08490a980a9409840864091749783807364536472607287a142a150a140818471547153714371a271765184a021a084909840632084a78173a07380735073a072607287a175a1a471a3716371a2717031)) = box27686_0_gram772_run0 := by decide +kernel

private def box27686_0_gram772_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram772_run0.bind (run row27686Orientation.signs 22 0x8160615086b960a996b861a5a68581939672857185419731503192a08490a980a94098408640917497838073))).map Grid.toRows)
private def box27686_0_gram772_run32 : Option (Grid 12) := box27686_0_gram772_run32Rows.map Grid.ofRows
private theorem box27686_0_gram772_run32_eq : (box27686_0_gram772_run0.bind (run row27686Orientation.signs 22 0x8160615086b960a996b861a5a68581939672857185419731503192a08490a980a94098408640917497838073)) = box27686_0_gram772_run32 := by decide +kernel

private theorem box27686_0_gram772_run : box27686_0_gram771_left.bind (run row27686Orientation.signs 54 0x8160615086b960a996b861a5a68581939672857185419731503192a08490a980a9409840864091749783807364536472607287a142a150a140818471547153714371a271765184a021a084909840632084a78173a07380735073a072607287a175a1a471a3716371a2717031) = box27686_0_gram772_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x8160615086b960a996b861a5a68581939672857185419731503192a08490a980a9409840864091749783807364536472607287a142a150a140818471547153714371a271765184a021a084909840632084a78173a07380735073a072607287a175a1a471a3716371a2717031 box27686_0_gram772_run0_eq (box27686_0_gram772_run32_eq)

def box27686_0_gram772 : Tree 12 := .close 54 0x8160615086b960a996b861a5a68581939672857185419731503192a08490a980a9409840864091749783807364536472607287a142a150a140818471547153714371a271765184a021a084909840632084a78173a07380735073a072607287a175a1a471a3716371a2717031
private theorem box27686_0_gram772_checked : box27686_0_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram771_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram772_run (by decide +kernel)

private def box27686_0_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram771_right.bind (run row27686Orientation.signs 23 0x81766175762161a5a653635252a1527121306320321021a760725371a27176512130321032a721a775a1a371a271))).map Grid.toRows)
private def box27686_0_gram773_run0 : Option (Grid 12) := box27686_0_gram773_run0Rows.map Grid.ofRows
private theorem box27686_0_gram773_run0_eq : (box27686_0_gram771_right.bind (run row27686Orientation.signs 23 0x81766175762161a5a653635252a1527121306320321021a760725371a27176512130321032a721a775a1a371a271)) = box27686_0_gram773_run0 := by decide +kernel

private theorem box27686_0_gram773_run : box27686_0_gram771_right.bind (run row27686Orientation.signs 23 0x81766175762161a5a653635252a1527121306320321021a760725371a27176512130321032a721a775a1a371a271) = box27686_0_gram773_run0 :=
  box27686_0_gram773_run0_eq

def box27686_0_gram773 : Tree 12 := .close 23 0x81766175762161a5a653635252a1527121306320321021a760725371a27176512130321032a721a775a1a371a271
private theorem box27686_0_gram773_checked : box27686_0_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram771_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram773_run (by decide +kernel)

def box27686_0_gram771 : Tree 12 := .split 2 0x817387a1 1 7 (-23295364777232) box27686_0_gram772 box27686_0_gram773
private theorem box27686_0_gram771_checked : box27686_0_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram770_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram771_run box27686_0_gram771_left_eq box27686_0_gram771_right_eq box27686_0_gram772_checked box27686_0_gram773_checked

private def box27686_0_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram770_right.bind (run row27686Orientation.signs 32 0x8176617587a3a372a2717621a3212130321032a721a761a5a271a621a3212130321021a7615252a1a27152712130321021a7a271213032a721a775a1a371a271))).map Grid.toRows)
private def box27686_0_gram774_run0 : Option (Grid 12) := box27686_0_gram774_run0Rows.map Grid.ofRows
private theorem box27686_0_gram774_run0_eq : (box27686_0_gram770_right.bind (run row27686Orientation.signs 32 0x8176617587a3a372a2717621a3212130321032a721a761a5a271a621a3212130321021a7615252a1a27152712130321021a7a271213032a721a775a1a371a271)) = box27686_0_gram774_run0 := by decide +kernel

private theorem box27686_0_gram774_run : box27686_0_gram770_right.bind (run row27686Orientation.signs 32 0x8176617587a3a372a2717621a3212130321032a721a761a5a271a621a3212130321021a7615252a1a27152712130321021a7a271213032a721a775a1a371a271) = box27686_0_gram774_run0 :=
  box27686_0_gram774_run0_eq

def box27686_0_gram774 : Tree 12 := .close 32 0x8176617587a3a372a2717621a3212130321032a721a761a5a271a621a3212130321021a7615252a1a27152712130321021a7a271213032a721a775a1a371a271
private theorem box27686_0_gram774_checked : box27686_0_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram770_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram774_run (by decide +kernel)

def box27686_0_gram770 : Tree 12 := .split 4 0x2173327092307031 1 10 (96893569394315) box27686_0_gram771 box27686_0_gram774
private theorem box27686_0_gram770_checked : box27686_0_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram769_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram770_run box27686_0_gram770_left_eq box27686_0_gram770_right_eq box27686_0_gram771_checked box27686_0_gram774_checked

private def box27686_0_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram769_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586719571762161a576a2a62121306120321021a797836072a27198302130321021a7807376a2a27195412130321021a79143a271213032a7a371437187317031))).map Grid.toRows)
private def box27686_0_gram775_run0 : Option (Grid 12) := box27686_0_gram775_run0Rows.map Grid.ofRows
private theorem box27686_0_gram775_run0_eq : (box27686_0_gram769_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586719571762161a576a2a62121306120321021a797836072a27198302130321021a7807376a2a27195412130321021a79143a271213032a7a371437187317031)) = box27686_0_gram775_run0 := by decide +kernel

private def box27686_0_gram775_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram775_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_0_gram775_run32 : Option (Grid 12) := box27686_0_gram775_run32Rows.map Grid.ofRows
private theorem box27686_0_gram775_run32_eq : (box27686_0_gram775_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_0_gram775_run32 := by decide +kernel

private theorem box27686_0_gram775_run : box27686_0_gram769_right.bind (run row27686Orientation.signs 36 0x86b996b898b6967586719571762161a576a2a62121306120321021a797836072a27198302130321021a7807376a2a27195412130321021a79143a271213032a7a371437187317031) = box27686_0_gram775_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b6967586719571762161a576a2a62121306120321021a797836072a27198302130321021a7807376a2a27195412130321021a79143a271213032a7a371437187317031 box27686_0_gram775_run0_eq (box27686_0_gram775_run32_eq)

def box27686_0_gram775 : Tree 12 := .close 36 0x86b996b898b6967586719571762161a576a2a62121306120321021a797836072a27198302130321021a7807376a2a27195412130321021a79143a271213032a7a371437187317031
private theorem box27686_0_gram775_checked : box27686_0_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram769_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram775_run (by decide +kernel)

def box27686_0_gram769 : Tree 12 := .split 5 0x3270a27375a1a3717031 3 7 (118875495783396) box27686_0_gram770 box27686_0_gram775
private theorem box27686_0_gram769_checked : box27686_0_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram767_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram769_run box27686_0_gram769_left_eq box27686_0_gram769_right_eq box27686_0_gram770_checked box27686_0_gram775_checked

def box27686_0_gram767 : Tree 12 := .split 4 0x84909830807387a1 1 7 (-32980851480554) box27686_0_gram768 box27686_0_gram769
private theorem box27686_0_gram767_checked : box27686_0_gram767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram753_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram767_run box27686_0_gram767_left_eq box27686_0_gram767_right_eq box27686_0_gram768_checked box27686_0_gram769_checked

def box27686_0_gram753 : Tree 12 := .split 1 0x7031 1 10 (84995899205686) box27686_0_gram754 box27686_0_gram767
theorem box27686_0_gram753_checked : box27686_0_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram752_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram753_run box27686_0_gram753_left_eq box27686_0_gram753_right_eq box27686_0_gram754_checked box27686_0_gram767_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
