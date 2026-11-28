module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11395 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11395_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11395Pattern row11395Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11395_6_start : Option (Grid 12) := box11395_6_startRows.map Grid.ofRows
private theorem box11395_6_start_eq : (some (angleStart row11395Pattern row11395Cuts (206004498580110, 206373934487043))) = box11395_6_start := by decide +kernel

private def box11395_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_start.bind (run row11395Orientation.signs 7 0x8143438140313270a18442536372))).map Grid.toRows)
private def box11395_6_gram0_run0 : Option (Grid 12) := box11395_6_gram0_run0Rows.map Grid.ofRows
private theorem box11395_6_gram0_run0_eq : (box11395_6_start.bind (run row11395Orientation.signs 7 0x8143438140313270a18442536372)) = box11395_6_gram0_run0 := by decide +kernel

private theorem box11395_6_gram0_run : box11395_6_start.bind (run row11395Orientation.signs 7 0x8143438140313270a18442536372) = box11395_6_gram0_run0 :=
  box11395_6_gram0_run0_eq

private def box11395_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram0_run0 0 0 3 6 (57379812656762) false).map Grid.toRows)
private def box11395_6_gram0_left : Option (Grid 12) := box11395_6_gram0_leftRows.map Grid.ofRows
private theorem box11395_6_gram0_left_eq : splitChild? row11395Orientation.signs box11395_6_gram0_run0 0 0 3 6 (57379812656762) false = box11395_6_gram0_left := by decide +kernel

private def box11395_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram0_run0 0 0 3 6 (57379812656762) true).map Grid.toRows)
private def box11395_6_gram0_right : Option (Grid 12) := box11395_6_gram0_rightRows.map Grid.ofRows
private theorem box11395_6_gram0_right_eq : splitChild? row11395Orientation.signs box11395_6_gram0_run0 0 0 3 6 (57379812656762) true = box11395_6_gram0_right := by decide +kernel

private theorem box11395_6_gram1_run : box11395_6_gram0_left.bind (run row11395Orientation.signs 0 0x0) = box11395_6_gram0_left :=
  run_from_zero row11395Orientation.signs 0 box11395_6_gram0_left

private def box11395_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram0_left 0 0 3 6 (-17117248258379) false).map Grid.toRows)
private def box11395_6_gram1_left : Option (Grid 12) := box11395_6_gram1_leftRows.map Grid.ofRows
private theorem box11395_6_gram1_left_eq : splitChild? row11395Orientation.signs box11395_6_gram0_left 0 0 3 6 (-17117248258379) false = box11395_6_gram1_left := by decide +kernel

private def box11395_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram0_left 0 0 3 6 (-17117248258379) true).map Grid.toRows)
private def box11395_6_gram1_right : Option (Grid 12) := box11395_6_gram1_rightRows.map Grid.ofRows
private theorem box11395_6_gram1_right_eq : splitChild? row11395Orientation.signs box11395_6_gram0_left 0 0 3 6 (-17117248258379) true = box11395_6_gram1_right := by decide +kernel

private def box11395_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram1_left.bind (run row11395Orientation.signs 3 0x613032767653))).map Grid.toRows)
private def box11395_6_gram2_run0 : Option (Grid 12) := box11395_6_gram2_run0Rows.map Grid.ofRows
private theorem box11395_6_gram2_run0_eq : (box11395_6_gram1_left.bind (run row11395Orientation.signs 3 0x613032767653)) = box11395_6_gram2_run0 := by decide +kernel

private theorem box11395_6_gram2_run : box11395_6_gram1_left.bind (run row11395Orientation.signs 3 0x613032767653) = box11395_6_gram2_run0 :=
  box11395_6_gram2_run0_eq

private def box11395_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram2_run0 0 0 2 3 (59388199036249) false).map Grid.toRows)
private def box11395_6_gram2_left : Option (Grid 12) := box11395_6_gram2_leftRows.map Grid.ofRows
private theorem box11395_6_gram2_left_eq : splitChild? row11395Orientation.signs box11395_6_gram2_run0 0 0 2 3 (59388199036249) false = box11395_6_gram2_left := by decide +kernel

private def box11395_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram2_run0 0 0 2 3 (59388199036249) true).map Grid.toRows)
private def box11395_6_gram2_right : Option (Grid 12) := box11395_6_gram2_rightRows.map Grid.ofRows
private theorem box11395_6_gram2_right_eq : splitChild? row11395Orientation.signs box11395_6_gram2_run0 0 0 2 3 (59388199036249) true = box11395_6_gram2_right := by decide +kernel

private def box11395_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram2_left.bind (run row11395Orientation.signs 32 0x645240314361421064a9a365a5836452a271a0714031a480421096b861a7a076a365a5838653a1727132613243817081a271a071a03160314031817061a721a7a276a365a583657376538143a582a3726372a1726172865271327032438121a7a276728576538253a17265326032a27182712130))).map Grid.toRows)
private def box11395_6_gram3_run0 : Option (Grid 12) := box11395_6_gram3_run0Rows.map Grid.ofRows
private theorem box11395_6_gram3_run0_eq : (box11395_6_gram2_left.bind (run row11395Orientation.signs 32 0x645240314361421064a9a365a5836452a271a0714031a480421096b861a7a076a365a5838653a1727132613243817081a271a071a03160314031817061a721a7a276a365a583657376538143a582a3726372a1726172865271327032438121a7a276728576538253a17265326032a27182712130)) = box11395_6_gram3_run0 := by decide +kernel

private def box11395_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram3_run0.bind (run row11395Orientation.signs 26 0x645240314361421064a9a365a5836452a271a0714031a480421096b861a7a076a365a5838653a1727132613243817081a271a071))).map Grid.toRows)
private def box11395_6_gram3_run32 : Option (Grid 12) := box11395_6_gram3_run32Rows.map Grid.ofRows
private theorem box11395_6_gram3_run32_eq : (box11395_6_gram3_run0.bind (run row11395Orientation.signs 26 0x645240314361421064a9a365a5836452a271a0714031a480421096b861a7a076a365a5838653a1727132613243817081a271a071)) = box11395_6_gram3_run32 := by decide +kernel

private theorem box11395_6_gram3_run : box11395_6_gram2_left.bind (run row11395Orientation.signs 58 0x645240314361421064a9a365a5836452a271a0714031a480421096b861a7a076a365a5838653a1727132613243817081a271a071a03160314031817061a721a7a276a365a583657376538143a582a3726372a1726172865271327032438121a7a276728576538253a17265326032a27182712130) = box11395_6_gram3_run32 :=
  run_from_eq row11395Orientation.signs 32 26 0x645240314361421064a9a365a5836452a271a0714031a480421096b861a7a076a365a5838653a1727132613243817081a271a071a03160314031817061a721a7a276a365a583657376538143a582a3726372a1726172865271327032438121a7a276728576538253a17265326032a27182712130 box11395_6_gram3_run0_eq (box11395_6_gram3_run32_eq)

private def box11395_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram3_run32 0 0 3 6 (-50864584222535) false).map Grid.toRows)
private def box11395_6_gram3_left : Option (Grid 12) := box11395_6_gram3_leftRows.map Grid.ofRows
private theorem box11395_6_gram3_left_eq : splitChild? row11395Orientation.signs box11395_6_gram3_run32 0 0 3 6 (-50864584222535) false = box11395_6_gram3_left := by decide +kernel

private def box11395_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram3_run32 0 0 3 6 (-50864584222535) true).map Grid.toRows)
private def box11395_6_gram3_right : Option (Grid 12) := box11395_6_gram3_rightRows.map Grid.ofRows
private theorem box11395_6_gram3_right_eq : splitChild? row11395Orientation.signs box11395_6_gram3_run32 0 0 3 6 (-50864584222535) true = box11395_6_gram3_right := by decide +kernel

private def box11395_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram3_left.bind (run row11395Orientation.signs 19 0x2160213061a760a732a671a6a276a176a765a36565a36573a563706376536532613260326031))).map Grid.toRows)
private def box11395_6_gram4_run0 : Option (Grid 12) := box11395_6_gram4_run0Rows.map Grid.ofRows
private theorem box11395_6_gram4_run0_eq : (box11395_6_gram3_left.bind (run row11395Orientation.signs 19 0x2160213061a760a732a671a6a276a176a765a36565a36573a563706376536532613260326031)) = box11395_6_gram4_run0 := by decide +kernel

private theorem box11395_6_gram4_run : box11395_6_gram3_left.bind (run row11395Orientation.signs 19 0x2160213061a760a732a671a6a276a176a765a36565a36573a563706376536532613260326031) = box11395_6_gram4_run0 :=
  box11395_6_gram4_run0_eq

def box11395_6_gram4 : Tree 12 := .close 19 0x2160213061a760a732a671a6a276a176a765a36565a36573a563706376536532613260326031
private theorem box11395_6_gram4_checked : box11395_6_gram4.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box11395_6_gram4_run (by decide +kernel)

private def box11395_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram3_right.bind (run row11395Orientation.signs 32 0x62544263645342536543653264324361321064a996b861a7a475a583216386537653745364534253a1726532743271326132436142512130321064a996b861a7a276a365a5837163516321638653765364536532643261324361a4804210))).map Grid.toRows)
private def box11395_6_gram5_run0 : Option (Grid 12) := box11395_6_gram5_run0Rows.map Grid.ofRows
private theorem box11395_6_gram5_run0_eq : (box11395_6_gram3_right.bind (run row11395Orientation.signs 32 0x62544263645342536543653264324361321064a996b861a7a475a583216386537653745364534253a1726532743271326132436142512130321064a996b861a7a276a365a5837163516321638653765364536532643261324361a4804210)) = box11395_6_gram5_run0 := by decide +kernel

private def box11395_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram5_run0.bind (run row11395Orientation.signs 15 0x62544263645342536543653264324361321064a996b861a7a475a5832163))).map Grid.toRows)
private def box11395_6_gram5_run32 : Option (Grid 12) := box11395_6_gram5_run32Rows.map Grid.ofRows
private theorem box11395_6_gram5_run32_eq : (box11395_6_gram5_run0.bind (run row11395Orientation.signs 15 0x62544263645342536543653264324361321064a996b861a7a475a5832163)) = box11395_6_gram5_run32 := by decide +kernel

private theorem box11395_6_gram5_run : box11395_6_gram3_right.bind (run row11395Orientation.signs 47 0x62544263645342536543653264324361321064a996b861a7a475a583216386537653745364534253a1726532743271326132436142512130321064a996b861a7a276a365a5837163516321638653765364536532643261324361a4804210) = box11395_6_gram5_run32 :=
  run_from_eq row11395Orientation.signs 32 15 0x62544263645342536543653264324361321064a996b861a7a475a583216386537653745364534253a1726532743271326132436142512130321064a996b861a7a276a365a5837163516321638653765364536532643261324361a4804210 box11395_6_gram5_run0_eq (box11395_6_gram5_run32_eq)

def box11395_6_gram5 : Tree 12 := .close 47 0x62544263645342536543653264324361321064a996b861a7a475a583216386537653745364534253a1726532743271326132436142512130321064a996b861a7a276a365a5837163516321638653765364536532643261324361a4804210
private theorem box11395_6_gram5_checked : box11395_6_gram5.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box11395_6_gram5_run (by decide +kernel)

def box11395_6_gram3 : Tree 12 := .split 58 0x645240314361421064a9a365a5836452a271a0714031a480421096b861a7a076a365a5838653a1727132613243817081a271a071a03160314031817061a721a7a276a365a583657376538143a582a3726372a1726172865271327032438121a7a276728576538253a17265326032a27182712130 3 6 (-50864584222535) box11395_6_gram4 box11395_6_gram5
private theorem box11395_6_gram3_checked : box11395_6_gram3.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box11395_6_gram3_run box11395_6_gram3_left_eq box11395_6_gram3_right_eq box11395_6_gram4_checked box11395_6_gram5_checked

private def box11395_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_6_gram6_run0 : Option (Grid 12) := box11395_6_gram6_run0Rows.map Grid.ofRows
private theorem box11395_6_gram6_run0_eq : (box11395_6_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_6_gram6_run0 := by decide +kernel

private theorem box11395_6_gram6_run : box11395_6_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_6_gram6_run0 :=
  box11395_6_gram6_run0_eq

def box11395_6_gram6 : Tree 12 := .close 3 0x304140212130
private theorem box11395_6_gram6_checked : box11395_6_gram6.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box11395_6_gram6_run (by decide +kernel)

def box11395_6_gram2 : Tree 12 := .split 3 0x613032767653 2 3 (59388199036249) box11395_6_gram3 box11395_6_gram6
private theorem box11395_6_gram2_checked : box11395_6_gram2.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11395_6_gram2_run box11395_6_gram2_left_eq box11395_6_gram2_right_eq box11395_6_gram3_checked box11395_6_gram6_checked

private theorem box11395_6_gram7_run : box11395_6_gram1_right.bind (run row11395Orientation.signs 0 0x0) = box11395_6_gram1_right :=
  run_from_zero row11395Orientation.signs 0 box11395_6_gram1_right

private def box11395_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram1_right 0 0 2 3 (79816534292799) false).map Grid.toRows)
private def box11395_6_gram7_left : Option (Grid 12) := box11395_6_gram7_leftRows.map Grid.ofRows
private theorem box11395_6_gram7_left_eq : splitChild? row11395Orientation.signs box11395_6_gram1_right 0 0 2 3 (79816534292799) false = box11395_6_gram7_left := by decide +kernel

private def box11395_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram1_right 0 0 2 3 (79816534292799) true).map Grid.toRows)
private def box11395_6_gram7_right : Option (Grid 12) := box11395_6_gram7_rightRows.map Grid.ofRows
private theorem box11395_6_gram7_right_eq : splitChild? row11395Orientation.signs box11395_6_gram1_right 0 0 2 3 (79816534292799) true = box11395_6_gram7_right := by decide +kernel

private def box11395_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram7_left.bind (run row11395Orientation.signs 1 0x8273))).map Grid.toRows)
private def box11395_6_gram8_run0 : Option (Grid 12) := box11395_6_gram8_run0Rows.map Grid.ofRows
private theorem box11395_6_gram8_run0_eq : (box11395_6_gram7_left.bind (run row11395Orientation.signs 1 0x8273)) = box11395_6_gram8_run0 := by decide +kernel

private theorem box11395_6_gram8_run : box11395_6_gram7_left.bind (run row11395Orientation.signs 1 0x8273) = box11395_6_gram8_run0 :=
  box11395_6_gram8_run0_eq

private def box11395_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram8_run0 0 0 3 6 (20131282199191) false).map Grid.toRows)
private def box11395_6_gram8_left : Option (Grid 12) := box11395_6_gram8_leftRows.map Grid.ofRows
private theorem box11395_6_gram8_left_eq : splitChild? row11395Orientation.signs box11395_6_gram8_run0 0 0 3 6 (20131282199191) false = box11395_6_gram8_left := by decide +kernel

private def box11395_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram8_run0 0 0 3 6 (20131282199191) true).map Grid.toRows)
private def box11395_6_gram8_right : Option (Grid 12) := box11395_6_gram8_rightRows.map Grid.ofRows
private theorem box11395_6_gram8_right_eq : splitChild? row11395Orientation.signs box11395_6_gram8_run0 0 0 3 6 (20131282199191) true = box11395_6_gram8_right := by decide +kernel

private def box11395_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram8_left.bind (run row11395Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box11395_6_gram9_run0 : Option (Grid 12) := box11395_6_gram9_run0Rows.map Grid.ofRows
private theorem box11395_6_gram9_run0_eq : (box11395_6_gram8_left.bind (run row11395Orientation.signs 2 0x61306032)) = box11395_6_gram9_run0 := by decide +kernel

private theorem box11395_6_gram9_run : box11395_6_gram8_left.bind (run row11395Orientation.signs 2 0x61306032) = box11395_6_gram9_run0 :=
  box11395_6_gram9_run0_eq

private def box11395_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram9_run0 0 0 2 3 (49940321189388) false).map Grid.toRows)
private def box11395_6_gram9_left : Option (Grid 12) := box11395_6_gram9_leftRows.map Grid.ofRows
private theorem box11395_6_gram9_left_eq : splitChild? row11395Orientation.signs box11395_6_gram9_run0 0 0 2 3 (49940321189388) false = box11395_6_gram9_left := by decide +kernel

private def box11395_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram9_run0 0 0 2 3 (49940321189388) true).map Grid.toRows)
private def box11395_6_gram9_right : Option (Grid 12) := box11395_6_gram9_rightRows.map Grid.ofRows
private theorem box11395_6_gram9_right_eq : splitChild? row11395Orientation.signs box11395_6_gram9_run0 0 0 2 3 (49940321189388) true = box11395_6_gram9_right := by decide +kernel

private def box11395_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram9_left.bind (run row11395Orientation.signs 32 0x4031431043654065645360434031431040b864a843a8a365b084b072b480a4b9b4a9a475a583b263ba72b372b072b4807480a365b084a583b263b372b07264324031b4804210a365a583b263b063b3724381a27140318170a365a583b2638143b372a172438170818170a365a583b2638143b372a362713270324381a271a586b276a27672858163865376538253a172506264526532613260325032a2712130))).map Grid.toRows)
private def box11395_6_gram10_run0 : Option (Grid 12) := box11395_6_gram10_run0Rows.map Grid.ofRows
private theorem box11395_6_gram10_run0_eq : (box11395_6_gram9_left.bind (run row11395Orientation.signs 32 0x4031431043654065645360434031431040b864a843a8a365b084b072b480a4b9b4a9a475a583b263ba72b372b072b4807480a365b084a583b263b372b07264324031b4804210a365a583b263b063b3724381a27140318170a365a583b2638143b372a172438170818170a365a583b2638143b372a362713270324381a271a586b276a27672858163865376538253a172506264526532613260325032a2712130)) = box11395_6_gram10_run0 := by decide +kernel

private def box11395_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram10_run0.bind (run row11395Orientation.signs 32 0x4031431043654065645360434031431040b864a843a8a365b084b072b480a4b9b4a9a475a583b263ba72b372b072b4807480a365b084a583b263b372b07264324031b4804210a365a583b263b063b3724381a27140318170a365a583b2638143))).map Grid.toRows)
private def box11395_6_gram10_run32 : Option (Grid 12) := box11395_6_gram10_run32Rows.map Grid.ofRows
private theorem box11395_6_gram10_run32_eq : (box11395_6_gram10_run0.bind (run row11395Orientation.signs 32 0x4031431043654065645360434031431040b864a843a8a365b084b072b480a4b9b4a9a475a583b263ba72b372b072b4807480a365b084a583b263b372b07264324031b4804210a365a583b263b063b3724381a27140318170a365a583b2638143)) = box11395_6_gram10_run32 := by decide +kernel

private def box11395_6_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram10_run32.bind (run row11395Orientation.signs 16 0x4031431043654065645360434031431040b864a843a8a365b084b072b480a4b9))).map Grid.toRows)
private def box11395_6_gram10_run64 : Option (Grid 12) := box11395_6_gram10_run64Rows.map Grid.ofRows
private theorem box11395_6_gram10_run64_eq : (box11395_6_gram10_run32.bind (run row11395Orientation.signs 16 0x4031431043654065645360434031431040b864a843a8a365b084b072b480a4b9)) = box11395_6_gram10_run64 := by decide +kernel

private theorem box11395_6_gram10_run : box11395_6_gram9_left.bind (run row11395Orientation.signs 80 0x4031431043654065645360434031431040b864a843a8a365b084b072b480a4b9b4a9a475a583b263ba72b372b072b4807480a365b084a583b263b372b07264324031b4804210a365a583b263b063b3724381a27140318170a365a583b2638143b372a172438170818170a365a583b2638143b372a362713270324381a271a586b276a27672858163865376538253a172506264526532613260325032a2712130) = box11395_6_gram10_run64 :=
  run_from_eq row11395Orientation.signs 32 48 0x4031431043654065645360434031431040b864a843a8a365b084b072b480a4b9b4a9a475a583b263ba72b372b072b4807480a365b084a583b263b372b07264324031b4804210a365a583b263b063b3724381a27140318170a365a583b2638143b372a172438170818170a365a583b2638143b372a362713270324381a271a586b276a27672858163865376538253a172506264526532613260325032a2712130 box11395_6_gram10_run0_eq (run_from_eq row11395Orientation.signs 32 16 0x4031431043654065645360434031431040b864a843a8a365b084b072b480a4b9b4a9a475a583b263ba72b372b072b4807480a365b084a583b263b372b07264324031b4804210a365a583b263b063b3724381a27140318170a365a583b2638143 box11395_6_gram10_run32_eq (box11395_6_gram10_run64_eq))

def box11395_6_gram10 : Tree 12 := .close 80 0x4031431043654065645360434031431040b864a843a8a365b084b072b480a4b9b4a9a475a583b263ba72b372b072b4807480a365b084a583b263b372b07264324031b4804210a365a583b263b063b3724381a27140318170a365a583b2638143b372a172438170818170a365a583b2638143b372a362713270324381a271a586b276a27672858163865376538253a172506264526532613260325032a2712130
private theorem box11395_6_gram10_checked : box11395_6_gram10.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box11395_6_gram10_run (by decide +kernel)

private def box11395_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram9_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_6_gram11_run0 : Option (Grid 12) := box11395_6_gram11_run0Rows.map Grid.ofRows
private theorem box11395_6_gram11_run0_eq : (box11395_6_gram9_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_6_gram11_run0 := by decide +kernel

private theorem box11395_6_gram11_run : box11395_6_gram9_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_6_gram11_run0 :=
  box11395_6_gram11_run0_eq

def box11395_6_gram11 : Tree 12 := .close 3 0x304140212130
private theorem box11395_6_gram11_checked : box11395_6_gram11.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box11395_6_gram11_run (by decide +kernel)

def box11395_6_gram9 : Tree 12 := .split 2 0x61306032 2 3 (49940321189388) box11395_6_gram10 box11395_6_gram11
private theorem box11395_6_gram9_checked : box11395_6_gram9.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box11395_6_gram9_run box11395_6_gram9_left_eq box11395_6_gram9_right_eq box11395_6_gram10_checked box11395_6_gram11_checked

private theorem box11395_6_gram12_run : box11395_6_gram8_right.bind (run row11395Orientation.signs 0 0x0) = box11395_6_gram8_right :=
  run_from_zero row11395Orientation.signs 0 box11395_6_gram8_right

private def box11395_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram8_right 0 0 2 3 (49940321189388) false).map Grid.toRows)
private def box11395_6_gram12_left : Option (Grid 12) := box11395_6_gram12_leftRows.map Grid.ofRows
private theorem box11395_6_gram12_left_eq : splitChild? row11395Orientation.signs box11395_6_gram8_right 0 0 2 3 (49940321189388) false = box11395_6_gram12_left := by decide +kernel

private def box11395_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram8_right 0 0 2 3 (49940321189388) true).map Grid.toRows)
private def box11395_6_gram12_right : Option (Grid 12) := box11395_6_gram12_rightRows.map Grid.ofRows
private theorem box11395_6_gram12_right_eq : splitChild? row11395Orientation.signs box11395_6_gram8_right 0 0 2 3 (49940321189388) true = box11395_6_gram12_right := by decide +kernel

private def box11395_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram12_left.bind (run row11395Orientation.signs 32 0x64a884a6847586a47453645374324310a4b942b840b864a8b08480b3b4534253ba72b372b072b53240314310a4b940b880b3b263b372b072a2714031b480b084b263ba72b372a172b072438140318170b263b37270324381b276728586537653825364526532a2712130))).map Grid.toRows)
private def box11395_6_gram13_run0 : Option (Grid 12) := box11395_6_gram13_run0Rows.map Grid.ofRows
private theorem box11395_6_gram13_run0_eq : (box11395_6_gram12_left.bind (run row11395Orientation.signs 32 0x64a884a6847586a47453645374324310a4b942b840b864a8b08480b3b4534253ba72b372b072b53240314310a4b940b880b3b263b372b072a2714031b480b084b263ba72b372a172b072438140318170b263b37270324381b276728586537653825364526532a2712130)) = box11395_6_gram13_run0 := by decide +kernel

private def box11395_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram13_run0.bind (run row11395Orientation.signs 21 0x64a884a6847586a47453645374324310a4b942b840b864a8b08480b3b4534253ba72b372b072b5324031))).map Grid.toRows)
private def box11395_6_gram13_run32 : Option (Grid 12) := box11395_6_gram13_run32Rows.map Grid.ofRows
private theorem box11395_6_gram13_run32_eq : (box11395_6_gram13_run0.bind (run row11395Orientation.signs 21 0x64a884a6847586a47453645374324310a4b942b840b864a8b08480b3b4534253ba72b372b072b5324031)) = box11395_6_gram13_run32 := by decide +kernel

private theorem box11395_6_gram13_run : box11395_6_gram12_left.bind (run row11395Orientation.signs 53 0x64a884a6847586a47453645374324310a4b942b840b864a8b08480b3b4534253ba72b372b072b53240314310a4b940b880b3b263b372b072a2714031b480b084b263ba72b372a172b072438140318170b263b37270324381b276728586537653825364526532a2712130) = box11395_6_gram13_run32 :=
  run_from_eq row11395Orientation.signs 32 21 0x64a884a6847586a47453645374324310a4b942b840b864a8b08480b3b4534253ba72b372b072b53240314310a4b940b880b3b263b372b072a2714031b480b084b263ba72b372a172b072438140318170b263b37270324381b276728586537653825364526532a2712130 box11395_6_gram13_run0_eq (box11395_6_gram13_run32_eq)

def box11395_6_gram13 : Tree 12 := .close 53 0x64a884a6847586a47453645374324310a4b942b840b864a8b08480b3b4534253ba72b372b072b53240314310a4b940b880b3b263b372b072a2714031b480b084b263ba72b372a172b072438140318170b263b37270324381b276728586537653825364526532a2712130
private theorem box11395_6_gram13_checked : box11395_6_gram13.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box11395_6_gram13_run (by decide +kernel)

private def box11395_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram12_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_6_gram14_run0 : Option (Grid 12) := box11395_6_gram14_run0Rows.map Grid.ofRows
private theorem box11395_6_gram14_run0_eq : (box11395_6_gram12_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_6_gram14_run0 := by decide +kernel

private theorem box11395_6_gram14_run : box11395_6_gram12_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_6_gram14_run0 :=
  box11395_6_gram14_run0_eq

def box11395_6_gram14 : Tree 12 := .close 3 0x304140212130
private theorem box11395_6_gram14_checked : box11395_6_gram14.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box11395_6_gram14_run (by decide +kernel)

def box11395_6_gram12 : Tree 12 := .split 0 0x0 2 3 (49940321189388) box11395_6_gram13 box11395_6_gram14
private theorem box11395_6_gram12_checked : box11395_6_gram12.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box11395_6_gram12_run box11395_6_gram12_left_eq box11395_6_gram12_right_eq box11395_6_gram13_checked box11395_6_gram14_checked

def box11395_6_gram8 : Tree 12 := .split 1 0x8273 3 6 (20131282199191) box11395_6_gram9 box11395_6_gram12
private theorem box11395_6_gram8_checked : box11395_6_gram8.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box11395_6_gram8_run box11395_6_gram8_left_eq box11395_6_gram8_right_eq box11395_6_gram9_checked box11395_6_gram12_checked

private def box11395_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_6_gram15_run0 : Option (Grid 12) := box11395_6_gram15_run0Rows.map Grid.ofRows
private theorem box11395_6_gram15_run0_eq : (box11395_6_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_6_gram15_run0 := by decide +kernel

private theorem box11395_6_gram15_run : box11395_6_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_6_gram15_run0 :=
  box11395_6_gram15_run0_eq

def box11395_6_gram15 : Tree 12 := .close 3 0x304140212130
private theorem box11395_6_gram15_checked : box11395_6_gram15.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box11395_6_gram15_run (by decide +kernel)

def box11395_6_gram7 : Tree 12 := .split 0 0x0 2 3 (79816534292799) box11395_6_gram8 box11395_6_gram15
private theorem box11395_6_gram7_checked : box11395_6_gram7.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11395_6_gram7_run box11395_6_gram7_left_eq box11395_6_gram7_right_eq box11395_6_gram8_checked box11395_6_gram15_checked

def box11395_6_gram1 : Tree 12 := .split 0 0x0 3 6 (-17117248258379) box11395_6_gram2 box11395_6_gram7
private theorem box11395_6_gram1_checked : box11395_6_gram1.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11395_6_gram1_run box11395_6_gram1_left_eq box11395_6_gram1_right_eq box11395_6_gram2_checked box11395_6_gram7_checked

private theorem box11395_6_gram16_run : box11395_6_gram0_right.bind (run row11395Orientation.signs 0 0x0) = box11395_6_gram0_right :=
  run_from_zero row11395Orientation.signs 0 box11395_6_gram0_right

private def box11395_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram0_right 0 0 3 6 (131876873571902) false).map Grid.toRows)
private def box11395_6_gram16_left : Option (Grid 12) := box11395_6_gram16_leftRows.map Grid.ofRows
private theorem box11395_6_gram16_left_eq : splitChild? row11395Orientation.signs box11395_6_gram0_right 0 0 3 6 (131876873571902) false = box11395_6_gram16_left := by decide +kernel

private def box11395_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram0_right 0 0 3 6 (131876873571902) true).map Grid.toRows)
private def box11395_6_gram16_right : Option (Grid 12) := box11395_6_gram16_rightRows.map Grid.ofRows
private theorem box11395_6_gram16_right_eq : splitChild? row11395Orientation.signs box11395_6_gram0_right 0 0 3 6 (131876873571902) true = box11395_6_gram16_right := by decide +kernel

private theorem box11395_6_gram17_run : box11395_6_gram16_left.bind (run row11395Orientation.signs 0 0x0) = box11395_6_gram16_left :=
  run_from_zero row11395Orientation.signs 0 box11395_6_gram16_left

private def box11395_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram16_left 0 0 2 3 (79816534292799) false).map Grid.toRows)
private def box11395_6_gram17_left : Option (Grid 12) := box11395_6_gram17_leftRows.map Grid.ofRows
private theorem box11395_6_gram17_left_eq : splitChild? row11395Orientation.signs box11395_6_gram16_left 0 0 2 3 (79816534292799) false = box11395_6_gram17_left := by decide +kernel

private def box11395_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram16_left 0 0 2 3 (79816534292799) true).map Grid.toRows)
private def box11395_6_gram17_right : Option (Grid 12) := box11395_6_gram17_rightRows.map Grid.ofRows
private theorem box11395_6_gram17_right_eq : splitChild? row11395Orientation.signs box11395_6_gram16_left 0 0 2 3 (79816534292799) true = box11395_6_gram17_right := by decide +kernel

private def box11395_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram17_left.bind (run row11395Orientation.signs 5 0x65727632728582538273))).map Grid.toRows)
private def box11395_6_gram18_run0 : Option (Grid 12) := box11395_6_gram18_run0Rows.map Grid.ofRows
private theorem box11395_6_gram18_run0_eq : (box11395_6_gram17_left.bind (run row11395Orientation.signs 5 0x65727632728582538273)) = box11395_6_gram18_run0 := by decide +kernel

private theorem box11395_6_gram18_run : box11395_6_gram17_left.bind (run row11395Orientation.signs 5 0x65727632728582538273) = box11395_6_gram18_run0 :=
  box11395_6_gram18_run0_eq

private def box11395_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram18_run0 0 0 3 6 (94628343114332) false).map Grid.toRows)
private def box11395_6_gram18_left : Option (Grid 12) := box11395_6_gram18_leftRows.map Grid.ofRows
private theorem box11395_6_gram18_left_eq : splitChild? row11395Orientation.signs box11395_6_gram18_run0 0 0 3 6 (94628343114332) false = box11395_6_gram18_left := by decide +kernel

private def box11395_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram18_run0 0 0 3 6 (94628343114332) true).map Grid.toRows)
private def box11395_6_gram18_right : Option (Grid 12) := box11395_6_gram18_rightRows.map Grid.ofRows
private theorem box11395_6_gram18_right_eq : splitChild? row11395Orientation.signs box11395_6_gram18_run0 0 0 3 6 (94628343114332) true = box11395_6_gram18_right := by decide +kernel

private def box11395_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram18_left.bind (run row11395Orientation.signs 3 0xb27676536532))).map Grid.toRows)
private def box11395_6_gram19_run0 : Option (Grid 12) := box11395_6_gram19_run0Rows.map Grid.ofRows
private theorem box11395_6_gram19_run0_eq : (box11395_6_gram18_left.bind (run row11395Orientation.signs 3 0xb27676536532)) = box11395_6_gram19_run0 := by decide +kernel

private theorem box11395_6_gram19_run : box11395_6_gram18_left.bind (run row11395Orientation.signs 3 0xb27676536532) = box11395_6_gram19_run0 :=
  box11395_6_gram19_run0_eq

private def box11395_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram19_run0 0 0 2 3 (49940321189388) false).map Grid.toRows)
private def box11395_6_gram19_left : Option (Grid 12) := box11395_6_gram19_leftRows.map Grid.ofRows
private theorem box11395_6_gram19_left_eq : splitChild? row11395Orientation.signs box11395_6_gram19_run0 0 0 2 3 (49940321189388) false = box11395_6_gram19_left := by decide +kernel

private def box11395_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram19_run0 0 0 2 3 (49940321189388) true).map Grid.toRows)
private def box11395_6_gram19_right : Option (Grid 12) := box11395_6_gram19_rightRows.map Grid.ofRows
private theorem box11395_6_gram19_right_eq : splitChild? row11395Orientation.signs box11395_6_gram19_run0 0 0 2 3 (49940321189388) true = box11395_6_gram19_right := by decide +kernel

private def box11395_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram19_left.bind (run row11395Orientation.signs 32 0x5321321051b721b751b421b4b19442b34253b54391b2b532b432b13271329241b3214321b19421b34253b432431040b891a4b194b08480b3b2634253b372b072b43240314310a4b940b892b691a4b08480b3b2634253ba72b372b0724031b4804310a4b940b880b3b263ba72b372b0724031b480431040b8b084b263b372b0724031b480b263b372a172b0727132703243818170a2867285b26386538253b372653270322130))).map Grid.toRows)
private def box11395_6_gram20_run0 : Option (Grid 12) := box11395_6_gram20_run0Rows.map Grid.ofRows
private theorem box11395_6_gram20_run0_eq : (box11395_6_gram19_left.bind (run row11395Orientation.signs 32 0x5321321051b721b751b421b4b19442b34253b54391b2b532b432b13271329241b3214321b19421b34253b432431040b891a4b194b08480b3b2634253b372b072b43240314310a4b940b892b691a4b08480b3b2634253ba72b372b0724031b4804310a4b940b880b3b263ba72b372b0724031b480431040b8b084b263b372b0724031b480b263b372a172b0727132703243818170a2867285b26386538253b372653270322130)) = box11395_6_gram20_run0 := by decide +kernel

private def box11395_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram20_run0.bind (run row11395Orientation.signs 32 0x5321321051b721b751b421b4b19442b34253b54391b2b532b432b13271329241b3214321b19421b34253b432431040b891a4b194b08480b3b2634253b372b072b43240314310a4b940b892b691a4b08480b3b2634253ba72b372b0724031b4804310a4b940b8))).map Grid.toRows)
private def box11395_6_gram20_run32 : Option (Grid 12) := box11395_6_gram20_run32Rows.map Grid.ofRows
private theorem box11395_6_gram20_run32_eq : (box11395_6_gram20_run0.bind (run row11395Orientation.signs 32 0x5321321051b721b751b421b4b19442b34253b54391b2b532b432b13271329241b3214321b19421b34253b432431040b891a4b194b08480b3b2634253b372b072b43240314310a4b940b892b691a4b08480b3b2634253ba72b372b0724031b4804310a4b940b8)) = box11395_6_gram20_run32 := by decide +kernel

private def box11395_6_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram20_run32.bind (run row11395Orientation.signs 19 0x5321321051b721b751b421b4b19442b34253b54391b2b532b432b13271329241b3214321b194))).map Grid.toRows)
private def box11395_6_gram20_run64 : Option (Grid 12) := box11395_6_gram20_run64Rows.map Grid.ofRows
private theorem box11395_6_gram20_run64_eq : (box11395_6_gram20_run32.bind (run row11395Orientation.signs 19 0x5321321051b721b751b421b4b19442b34253b54391b2b532b432b13271329241b3214321b194)) = box11395_6_gram20_run64 := by decide +kernel

private theorem box11395_6_gram20_run : box11395_6_gram19_left.bind (run row11395Orientation.signs 83 0x5321321051b721b751b421b4b19442b34253b54391b2b532b432b13271329241b3214321b19421b34253b432431040b891a4b194b08480b3b2634253b372b072b43240314310a4b940b892b691a4b08480b3b2634253ba72b372b0724031b4804310a4b940b880b3b263ba72b372b0724031b480431040b8b084b263b372b0724031b480b263b372a172b0727132703243818170a2867285b26386538253b372653270322130) = box11395_6_gram20_run64 :=
  run_from_eq row11395Orientation.signs 32 51 0x5321321051b721b751b421b4b19442b34253b54391b2b532b432b13271329241b3214321b19421b34253b432431040b891a4b194b08480b3b2634253b372b072b43240314310a4b940b892b691a4b08480b3b2634253ba72b372b0724031b4804310a4b940b880b3b263ba72b372b0724031b480431040b8b084b263b372b0724031b480b263b372a172b0727132703243818170a2867285b26386538253b372653270322130 box11395_6_gram20_run0_eq (run_from_eq row11395Orientation.signs 32 19 0x5321321051b721b751b421b4b19442b34253b54391b2b532b432b13271329241b3214321b19421b34253b432431040b891a4b194b08480b3b2634253b372b072b43240314310a4b940b892b691a4b08480b3b2634253ba72b372b0724031b4804310a4b940b8 box11395_6_gram20_run32_eq (box11395_6_gram20_run64_eq))

def box11395_6_gram20 : Tree 12 := .close 83 0x5321321051b721b751b421b4b19442b34253b54391b2b532b432b13271329241b3214321b19421b34253b432431040b891a4b194b08480b3b2634253b372b072b43240314310a4b940b892b691a4b08480b3b2634253ba72b372b0724031b4804310a4b940b880b3b263ba72b372b0724031b480431040b8b084b263b372b0724031b480b263b372a172b0727132703243818170a2867285b26386538253b372653270322130
private theorem box11395_6_gram20_checked : box11395_6_gram20.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box11395_6_gram20_run (by decide +kernel)

private def box11395_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram19_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_6_gram21_run0 : Option (Grid 12) := box11395_6_gram21_run0Rows.map Grid.ofRows
private theorem box11395_6_gram21_run0_eq : (box11395_6_gram19_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_6_gram21_run0 := by decide +kernel

private theorem box11395_6_gram21_run : box11395_6_gram19_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_6_gram21_run0 :=
  box11395_6_gram21_run0_eq

def box11395_6_gram21 : Tree 12 := .close 3 0x304140212130
private theorem box11395_6_gram21_checked : box11395_6_gram21.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box11395_6_gram21_run (by decide +kernel)

def box11395_6_gram19 : Tree 12 := .split 3 0xb27676536532 2 3 (49940321189388) box11395_6_gram20 box11395_6_gram21
private theorem box11395_6_gram19_checked : box11395_6_gram19.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box11395_6_gram19_run box11395_6_gram19_left_eq box11395_6_gram19_right_eq box11395_6_gram20_checked box11395_6_gram21_checked

private def box11395_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram18_right.bind (run row11395Orientation.signs 5 0xb2767653653265737632))).map Grid.toRows)
private def box11395_6_gram22_run0 : Option (Grid 12) := box11395_6_gram22_run0Rows.map Grid.ofRows
private theorem box11395_6_gram22_run0_eq : (box11395_6_gram18_right.bind (run row11395Orientation.signs 5 0xb2767653653265737632)) = box11395_6_gram22_run0 := by decide +kernel

private theorem box11395_6_gram22_run : box11395_6_gram18_right.bind (run row11395Orientation.signs 5 0xb2767653653265737632) = box11395_6_gram22_run0 :=
  box11395_6_gram22_run0_eq

private def box11395_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram22_run0 0 0 2 3 (49940321189388) false).map Grid.toRows)
private def box11395_6_gram22_left : Option (Grid 12) := box11395_6_gram22_leftRows.map Grid.ofRows
private theorem box11395_6_gram22_left_eq : splitChild? row11395Orientation.signs box11395_6_gram22_run0 0 0 2 3 (49940321189388) false = box11395_6_gram22_left := by decide +kernel

private def box11395_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram22_run0 0 0 2 3 (49940321189388) true).map Grid.toRows)
private def box11395_6_gram22_right : Option (Grid 12) := box11395_6_gram22_rightRows.map Grid.ofRows
private theorem box11395_6_gram22_right_eq : splitChild? row11395Orientation.signs box11395_6_gram22_run0 0 0 2 3 (49940321189388) true = box11395_6_gram22_right := by decide +kernel

private def box11395_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram22_left.bind (run row11395Orientation.signs 19 0xb273b2637253b3623241213032b6b375b573b563b263b372b3627285b2638253b372b3626532))).map Grid.toRows)
private def box11395_6_gram23_run0 : Option (Grid 12) := box11395_6_gram23_run0Rows.map Grid.ofRows
private theorem box11395_6_gram23_run0_eq : (box11395_6_gram22_left.bind (run row11395Orientation.signs 19 0xb273b2637253b3623241213032b6b375b573b563b263b372b3627285b2638253b372b3626532)) = box11395_6_gram23_run0 := by decide +kernel

private theorem box11395_6_gram23_run : box11395_6_gram22_left.bind (run row11395Orientation.signs 19 0xb273b2637253b3623241213032b6b375b573b563b263b372b3627285b2638253b372b3626532) = box11395_6_gram23_run0 :=
  box11395_6_gram23_run0_eq

def box11395_6_gram23 : Tree 12 := .close 19 0xb273b2637253b3623241213032b6b375b573b563b263b372b3627285b2638253b372b3626532
private theorem box11395_6_gram23_checked : box11395_6_gram23.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box11395_6_gram23_run (by decide +kernel)

private def box11395_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram22_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_6_gram24_run0 : Option (Grid 12) := box11395_6_gram24_run0Rows.map Grid.ofRows
private theorem box11395_6_gram24_run0_eq : (box11395_6_gram22_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_6_gram24_run0 := by decide +kernel

private theorem box11395_6_gram24_run : box11395_6_gram22_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_6_gram24_run0 :=
  box11395_6_gram24_run0_eq

def box11395_6_gram24 : Tree 12 := .close 3 0x304140212130
private theorem box11395_6_gram24_checked : box11395_6_gram24.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box11395_6_gram24_run (by decide +kernel)

def box11395_6_gram22 : Tree 12 := .split 5 0xb2767653653265737632 2 3 (49940321189388) box11395_6_gram23 box11395_6_gram24
private theorem box11395_6_gram22_checked : box11395_6_gram22.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box11395_6_gram22_run box11395_6_gram22_left_eq box11395_6_gram22_right_eq box11395_6_gram23_checked box11395_6_gram24_checked

def box11395_6_gram18 : Tree 12 := .split 5 0x65727632728582538273 3 6 (94628343114332) box11395_6_gram19 box11395_6_gram22
private theorem box11395_6_gram18_checked : box11395_6_gram18.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box11395_6_gram18_run box11395_6_gram18_left_eq box11395_6_gram18_right_eq box11395_6_gram19_checked box11395_6_gram22_checked

private def box11395_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram17_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_6_gram25_run0 : Option (Grid 12) := box11395_6_gram25_run0Rows.map Grid.ofRows
private theorem box11395_6_gram25_run0_eq : (box11395_6_gram17_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_6_gram25_run0 := by decide +kernel

private theorem box11395_6_gram25_run : box11395_6_gram17_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_6_gram25_run0 :=
  box11395_6_gram25_run0_eq

def box11395_6_gram25 : Tree 12 := .close 3 0x304140212130
private theorem box11395_6_gram25_checked : box11395_6_gram25.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box11395_6_gram25_run (by decide +kernel)

def box11395_6_gram17 : Tree 12 := .split 0 0x0 2 3 (79816534292799) box11395_6_gram18 box11395_6_gram25
private theorem box11395_6_gram17_checked : box11395_6_gram17.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box11395_6_gram17_run box11395_6_gram17_left_eq box11395_6_gram17_right_eq box11395_6_gram18_checked box11395_6_gram25_checked

private theorem box11395_6_gram26_run : box11395_6_gram16_right.bind (run row11395Orientation.signs 0 0x0) = box11395_6_gram16_right :=
  run_from_zero row11395Orientation.signs 0 box11395_6_gram16_right

private def box11395_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram16_right 0 0 2 3 (79816534292799) false).map Grid.toRows)
private def box11395_6_gram26_left : Option (Grid 12) := box11395_6_gram26_leftRows.map Grid.ofRows
private theorem box11395_6_gram26_left_eq : splitChild? row11395Orientation.signs box11395_6_gram16_right 0 0 2 3 (79816534292799) false = box11395_6_gram26_left := by decide +kernel

private def box11395_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram16_right 0 0 2 3 (79816534292799) true).map Grid.toRows)
private def box11395_6_gram26_right : Option (Grid 12) := box11395_6_gram26_rightRows.map Grid.ofRows
private theorem box11395_6_gram26_right_eq : splitChild? row11395Orientation.signs box11395_6_gram16_right 0 0 2 3 (79816534292799) true = box11395_6_gram26_right := by decide +kernel

private def box11395_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram26_left.bind (run row11395Orientation.signs 2 0x82538273))).map Grid.toRows)
private def box11395_6_gram27_run0 : Option (Grid 12) := box11395_6_gram27_run0Rows.map Grid.ofRows
private theorem box11395_6_gram27_run0_eq : (box11395_6_gram26_left.bind (run row11395Orientation.signs 2 0x82538273)) = box11395_6_gram27_run0 := by decide +kernel

private theorem box11395_6_gram27_run : box11395_6_gram26_left.bind (run row11395Orientation.signs 2 0x82538273) = box11395_6_gram27_run0 :=
  box11395_6_gram27_run0_eq

private def box11395_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram27_run0 0 0 3 6 (169125404029472) false).map Grid.toRows)
private def box11395_6_gram27_left : Option (Grid 12) := box11395_6_gram27_leftRows.map Grid.ofRows
private theorem box11395_6_gram27_left_eq : splitChild? row11395Orientation.signs box11395_6_gram27_run0 0 0 3 6 (169125404029472) false = box11395_6_gram27_left := by decide +kernel

private def box11395_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram27_run0 0 0 3 6 (169125404029472) true).map Grid.toRows)
private def box11395_6_gram27_right : Option (Grid 12) := box11395_6_gram27_rightRows.map Grid.ofRows
private theorem box11395_6_gram27_right_eq : splitChild? row11395Orientation.signs box11395_6_gram27_run0 0 0 3 6 (169125404029472) true = box11395_6_gram27_right := by decide +kernel

private def box11395_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram27_left.bind (run row11395Orientation.signs 6 0xb27676856532658286737632))).map Grid.toRows)
private def box11395_6_gram28_run0 : Option (Grid 12) := box11395_6_gram28_run0Rows.map Grid.ofRows
private theorem box11395_6_gram28_run0_eq : (box11395_6_gram27_left.bind (run row11395Orientation.signs 6 0xb27676856532658286737632)) = box11395_6_gram28_run0 := by decide +kernel

private theorem box11395_6_gram28_run : box11395_6_gram27_left.bind (run row11395Orientation.signs 6 0xb27676856532658286737632) = box11395_6_gram28_run0 :=
  box11395_6_gram28_run0_eq

private def box11395_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram28_run0 0 0 2 3 (49940321189388) false).map Grid.toRows)
private def box11395_6_gram28_left : Option (Grid 12) := box11395_6_gram28_leftRows.map Grid.ofRows
private theorem box11395_6_gram28_left_eq : splitChild? row11395Orientation.signs box11395_6_gram28_run0 0 0 2 3 (49940321189388) false = box11395_6_gram28_left := by decide +kernel

private def box11395_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_6_gram28_run0 0 0 2 3 (49940321189388) true).map Grid.toRows)
private def box11395_6_gram28_right : Option (Grid 12) := box11395_6_gram28_rightRows.map Grid.ofRows
private theorem box11395_6_gram28_right_eq : splitChild? row11395Orientation.signs box11395_6_gram28_run0 0 0 2 3 (49940321189388) true = box11395_6_gram28_right := by decide +kernel

private def box11395_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram28_left.bind (run row11395Orientation.signs 4 0x32b6b2737253b362))).map Grid.toRows)
private def box11395_6_gram29_run0 : Option (Grid 12) := box11395_6_gram29_run0Rows.map Grid.ofRows
private theorem box11395_6_gram29_run0_eq : (box11395_6_gram28_left.bind (run row11395Orientation.signs 4 0x32b6b2737253b362)) = box11395_6_gram29_run0 := by decide +kernel

private theorem box11395_6_gram29_run : box11395_6_gram28_left.bind (run row11395Orientation.signs 4 0x32b6b2737253b362) = box11395_6_gram29_run0 :=
  box11395_6_gram29_run0_eq

def box11395_6_gram29 : Tree 12 := .close 4 0x32b6b2737253b362
private theorem box11395_6_gram29_checked : box11395_6_gram29.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box11395_6_gram29_run (by decide +kernel)

private def box11395_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram28_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_6_gram30_run0 : Option (Grid 12) := box11395_6_gram30_run0Rows.map Grid.ofRows
private theorem box11395_6_gram30_run0_eq : (box11395_6_gram28_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_6_gram30_run0 := by decide +kernel

private theorem box11395_6_gram30_run : box11395_6_gram28_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_6_gram30_run0 :=
  box11395_6_gram30_run0_eq

def box11395_6_gram30 : Tree 12 := .close 3 0x304140212130
private theorem box11395_6_gram30_checked : box11395_6_gram30.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box11395_6_gram30_run (by decide +kernel)

def box11395_6_gram28 : Tree 12 := .split 6 0xb27676856532658286737632 2 3 (49940321189388) box11395_6_gram29 box11395_6_gram30
private theorem box11395_6_gram28_checked : box11395_6_gram28.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box11395_6_gram28_run box11395_6_gram28_left_eq box11395_6_gram28_right_eq box11395_6_gram29_checked box11395_6_gram30_checked

private def box11395_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram27_right.bind (run row11395Orientation.signs 5 0x82656583867365828630))).map Grid.toRows)
private def box11395_6_gram31_run0 : Option (Grid 12) := box11395_6_gram31_run0Rows.map Grid.ofRows
private theorem box11395_6_gram31_run0_eq : (box11395_6_gram27_right.bind (run row11395Orientation.signs 5 0x82656583867365828630)) = box11395_6_gram31_run0 := by decide +kernel

private theorem box11395_6_gram31_run : box11395_6_gram27_right.bind (run row11395Orientation.signs 5 0x82656583867365828630) = box11395_6_gram31_run0 :=
  box11395_6_gram31_run0_eq

def box11395_6_gram31 : Tree 12 := .close 5 0x82656583867365828630
private theorem box11395_6_gram31_checked : box11395_6_gram31.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box11395_6_gram31_run (by decide +kernel)

def box11395_6_gram27 : Tree 12 := .split 2 0x82538273 3 6 (169125404029472) box11395_6_gram28 box11395_6_gram31
private theorem box11395_6_gram27_checked : box11395_6_gram27.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box11395_6_gram27_run box11395_6_gram27_left_eq box11395_6_gram27_right_eq box11395_6_gram28_checked box11395_6_gram31_checked

private def box11395_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_6_gram26_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_6_gram32_run0 : Option (Grid 12) := box11395_6_gram32_run0Rows.map Grid.ofRows
private theorem box11395_6_gram32_run0_eq : (box11395_6_gram26_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_6_gram32_run0 := by decide +kernel

private theorem box11395_6_gram32_run : box11395_6_gram26_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_6_gram32_run0 :=
  box11395_6_gram32_run0_eq

def box11395_6_gram32 : Tree 12 := .close 3 0x304140212130
private theorem box11395_6_gram32_checked : box11395_6_gram32.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box11395_6_gram32_run (by decide +kernel)

def box11395_6_gram26 : Tree 12 := .split 0 0x0 2 3 (79816534292799) box11395_6_gram27 box11395_6_gram32
private theorem box11395_6_gram26_checked : box11395_6_gram26.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box11395_6_gram26_run box11395_6_gram26_left_eq box11395_6_gram26_right_eq box11395_6_gram27_checked box11395_6_gram32_checked

def box11395_6_gram16 : Tree 12 := .split 0 0x0 3 6 (131876873571902) box11395_6_gram17 box11395_6_gram26
private theorem box11395_6_gram16_checked : box11395_6_gram16.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11395_6_gram16_run box11395_6_gram16_left_eq box11395_6_gram16_right_eq box11395_6_gram17_checked box11395_6_gram26_checked

def box11395_6_gram0 : Tree 12 := .split 7 0x8143438140313270a18442536372 3 6 (57379812656762) box11395_6_gram1 box11395_6_gram16
private theorem box11395_6_gram0_checked : box11395_6_gram0.checkToFrom row11395Orientation.signs (fun _ => false) box11395_6_start = true :=
  Tree.checkToFrom_split_eq box11395_6_gram0_run box11395_6_gram0_left_eq box11395_6_gram0_right_eq box11395_6_gram1_checked box11395_6_gram16_checked

def box11395_6 : CoherenceTree 12 := .box box11395_6_gram0

theorem box11395_6_checked : box11395_6.withAngles row11395Pattern row11395Orientation.signs row11395Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11395Pattern) (s := row11395Orientation.signs) (cuts := row11395Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11395_6_gram0)
    box11395_6_start_eq box11395_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
