module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11395 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11395_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11395Pattern row11395Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11395_4_start : Option (Grid 12) := box11395_4_startRows.map Grid.ofRows
private theorem box11395_4_start_eq : (some (angleStart row11395Pattern row11395Cuts (205265626766245, 205635062673177))) = box11395_4_start := by decide +kernel

private def box11395_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_start.bind (run row11395Orientation.signs 8 0x403132704381a1834253814363724381))).map Grid.toRows)
private def box11395_4_gram0_run0 : Option (Grid 12) := box11395_4_gram0_run0Rows.map Grid.ofRows
private theorem box11395_4_gram0_run0_eq : (box11395_4_start.bind (run row11395Orientation.signs 8 0x403132704381a1834253814363724381)) = box11395_4_gram0_run0 := by decide +kernel

private theorem box11395_4_gram0_run : box11395_4_start.bind (run row11395Orientation.signs 8 0x403132704381a1834253814363724381) = box11395_4_gram0_run0 :=
  box11395_4_gram0_run0_eq

private def box11395_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram0_run0 0 0 3 6 (53740016632864) false).map Grid.toRows)
private def box11395_4_gram0_left : Option (Grid 12) := box11395_4_gram0_leftRows.map Grid.ofRows
private theorem box11395_4_gram0_left_eq : splitChild? row11395Orientation.signs box11395_4_gram0_run0 0 0 3 6 (53740016632864) false = box11395_4_gram0_left := by decide +kernel

private def box11395_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram0_run0 0 0 3 6 (53740016632864) true).map Grid.toRows)
private def box11395_4_gram0_right : Option (Grid 12) := box11395_4_gram0_rightRows.map Grid.ofRows
private theorem box11395_4_gram0_right_eq : splitChild? row11395Orientation.signs box11395_4_gram0_run0 0 0 3 6 (53740016632864) true = box11395_4_gram0_right := by decide +kernel

private theorem box11395_4_gram1_run : box11395_4_gram0_left.bind (run row11395Orientation.signs 0 0x0) = box11395_4_gram0_left :=
  run_from_zero row11395Orientation.signs 0 box11395_4_gram0_left

private def box11395_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram0_left 0 0 3 6 (-22207506387293) false).map Grid.toRows)
private def box11395_4_gram1_left : Option (Grid 12) := box11395_4_gram1_leftRows.map Grid.ofRows
private theorem box11395_4_gram1_left_eq : splitChild? row11395Orientation.signs box11395_4_gram0_left 0 0 3 6 (-22207506387293) false = box11395_4_gram1_left := by decide +kernel

private def box11395_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram0_left 0 0 3 6 (-22207506387293) true).map Grid.toRows)
private def box11395_4_gram1_right : Option (Grid 12) := box11395_4_gram1_rightRows.map Grid.ofRows
private theorem box11395_4_gram1_right_eq : splitChild? row11395Orientation.signs box11395_4_gram0_left 0 0 3 6 (-22207506387293) true = box11395_4_gram1_right := by decide +kernel

private def box11395_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram1_left.bind (run row11395Orientation.signs 3 0xa27632767653))).map Grid.toRows)
private def box11395_4_gram2_run0 : Option (Grid 12) := box11395_4_gram2_run0Rows.map Grid.ofRows
private theorem box11395_4_gram2_run0_eq : (box11395_4_gram1_left.bind (run row11395Orientation.signs 3 0xa27632767653)) = box11395_4_gram2_run0 := by decide +kernel

private theorem box11395_4_gram2_run : box11395_4_gram1_left.bind (run row11395Orientation.signs 3 0xa27632767653) = box11395_4_gram2_run0 :=
  box11395_4_gram2_run0_eq

private def box11395_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram2_run0 0 0 2 3 (58614808191213) false).map Grid.toRows)
private def box11395_4_gram2_left : Option (Grid 12) := box11395_4_gram2_leftRows.map Grid.ofRows
private theorem box11395_4_gram2_left_eq : splitChild? row11395Orientation.signs box11395_4_gram2_run0 0 0 2 3 (58614808191213) false = box11395_4_gram2_left := by decide +kernel

private def box11395_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram2_run0 0 0 2 3 (58614808191213) true).map Grid.toRows)
private def box11395_4_gram2_right : Option (Grid 12) := box11395_4_gram2_rightRows.map Grid.ofRows
private theorem box11395_4_gram2_right_eq : splitChild? row11395Orientation.signs box11395_4_gram2_run0 0 0 2 3 (58614808191213) true = box11395_4_gram2_right := by decide +kernel

private def box11395_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram2_left.bind (run row11395Orientation.signs 32 0x643243212130321064b9b4a996b821a7a27663a57285a475a365a58386537653745382534253ba72a1726532b43274327132a27143212130321021a7b276a27663a57285a365a583b263765382534253b3726372a1726532713243212130321021a7b276a2767285a365a583b263765382534253b372a172645265327132a271432121304210321021a7a276a365a58365737653a582a3726372a17286527132a27121a7a276728576538253a1726532a27182712130))).map Grid.toRows)
private def box11395_4_gram3_run0 : Option (Grid 12) := box11395_4_gram3_run0Rows.map Grid.ofRows
private theorem box11395_4_gram3_run0_eq : (box11395_4_gram2_left.bind (run row11395Orientation.signs 32 0x643243212130321064b9b4a996b821a7a27663a57285a475a365a58386537653745382534253ba72a1726532b43274327132a27143212130321021a7b276a27663a57285a365a583b263765382534253b3726372a1726532713243212130321021a7b276a2767285a365a583b263765382534253b372a172645265327132a271432121304210321021a7a276a365a58365737653a582a3726372a17286527132a27121a7a276728576538253a1726532a27182712130)) = box11395_4_gram3_run0 := by decide +kernel

private def box11395_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram3_run0.bind (run row11395Orientation.signs 32 0x643243212130321064b9b4a996b821a7a27663a57285a475a365a58386537653745382534253ba72a1726532b43274327132a27143212130321021a7b276a27663a57285a365a583b263765382534253b3726372a1726532713243212130321021a7b276a2767285a365a583b263765382534253b372))).map Grid.toRows)
private def box11395_4_gram3_run32 : Option (Grid 12) := box11395_4_gram3_run32Rows.map Grid.ofRows
private theorem box11395_4_gram3_run32_eq : (box11395_4_gram3_run0.bind (run row11395Orientation.signs 32 0x643243212130321064b9b4a996b821a7a27663a57285a475a365a58386537653745382534253ba72a1726532b43274327132a27143212130321021a7b276a27663a57285a365a583b263765382534253b3726372a1726532713243212130321021a7b276a2767285a365a583b263765382534253b372)) = box11395_4_gram3_run32 := by decide +kernel

private def box11395_4_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram3_run32.bind (run row11395Orientation.signs 27 0x643243212130321064b9b4a996b821a7a27663a57285a475a365a58386537653745382534253ba72a1726532b43274327132a2714321))).map Grid.toRows)
private def box11395_4_gram3_run64 : Option (Grid 12) := box11395_4_gram3_run64Rows.map Grid.ofRows
private theorem box11395_4_gram3_run64_eq : (box11395_4_gram3_run32.bind (run row11395Orientation.signs 27 0x643243212130321064b9b4a996b821a7a27663a57285a475a365a58386537653745382534253ba72a1726532b43274327132a2714321)) = box11395_4_gram3_run64 := by decide +kernel

private theorem box11395_4_gram3_run : box11395_4_gram2_left.bind (run row11395Orientation.signs 91 0x643243212130321064b9b4a996b821a7a27663a57285a475a365a58386537653745382534253ba72a1726532b43274327132a27143212130321021a7b276a27663a57285a365a583b263765382534253b3726372a1726532713243212130321021a7b276a2767285a365a583b263765382534253b372a172645265327132a271432121304210321021a7a276a365a58365737653a582a3726372a17286527132a27121a7a276728576538253a1726532a27182712130) = box11395_4_gram3_run64 :=
  run_from_eq row11395Orientation.signs 32 59 0x643243212130321064b9b4a996b821a7a27663a57285a475a365a58386537653745382534253ba72a1726532b43274327132a27143212130321021a7b276a27663a57285a365a583b263765382534253b3726372a1726532713243212130321021a7b276a2767285a365a583b263765382534253b372a172645265327132a271432121304210321021a7a276a365a58365737653a582a3726372a17286527132a27121a7a276728576538253a1726532a27182712130 box11395_4_gram3_run0_eq (run_from_eq row11395Orientation.signs 32 27 0x643243212130321064b9b4a996b821a7a27663a57285a475a365a58386537653745382534253ba72a1726532b43274327132a27143212130321021a7b276a27663a57285a365a583b263765382534253b3726372a1726532713243212130321021a7b276a2767285a365a583b263765382534253b372 box11395_4_gram3_run32_eq (box11395_4_gram3_run64_eq))

def box11395_4_gram3 : Tree 12 := .close 91 0x643243212130321064b9b4a996b821a7a27663a57285a475a365a58386537653745382534253ba72a1726532b43274327132a27143212130321021a7b276a27663a57285a365a583b263765382534253b3726372a1726532713243212130321021a7b276a2767285a365a583b263765382534253b372a172645265327132a271432121304210321021a7a276a365a58365737653a582a3726372a17286527132a27121a7a276728576538253a1726532a27182712130
private theorem box11395_4_gram3_checked : box11395_4_gram3.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box11395_4_gram3_run (by decide +kernel)

private def box11395_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_4_gram4_run0 : Option (Grid 12) := box11395_4_gram4_run0Rows.map Grid.ofRows
private theorem box11395_4_gram4_run0_eq : (box11395_4_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_4_gram4_run0 := by decide +kernel

private theorem box11395_4_gram4_run : box11395_4_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_4_gram4_run0 :=
  box11395_4_gram4_run0_eq

def box11395_4_gram4 : Tree 12 := .close 3 0x304140212130
private theorem box11395_4_gram4_checked : box11395_4_gram4.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box11395_4_gram4_run (by decide +kernel)

def box11395_4_gram2 : Tree 12 := .split 3 0xa27632767653 2 3 (58614808191213) box11395_4_gram3 box11395_4_gram4
private theorem box11395_4_gram2_checked : box11395_4_gram2.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11395_4_gram2_run box11395_4_gram2_left_eq box11395_4_gram2_right_eq box11395_4_gram3_checked box11395_4_gram4_checked

private theorem box11395_4_gram5_run : box11395_4_gram1_right.bind (run row11395Orientation.signs 0 0x0) = box11395_4_gram1_right :=
  run_from_zero row11395Orientation.signs 0 box11395_4_gram1_right

private def box11395_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram1_right 0 0 2 3 (79017094849231) false).map Grid.toRows)
private def box11395_4_gram5_left : Option (Grid 12) := box11395_4_gram5_leftRows.map Grid.ofRows
private theorem box11395_4_gram5_left_eq : splitChild? row11395Orientation.signs box11395_4_gram1_right 0 0 2 3 (79017094849231) false = box11395_4_gram5_left := by decide +kernel

private def box11395_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram1_right 0 0 2 3 (79017094849231) true).map Grid.toRows)
private def box11395_4_gram5_right : Option (Grid 12) := box11395_4_gram5_rightRows.map Grid.ofRows
private theorem box11395_4_gram5_right_eq : splitChild? row11395Orientation.signs box11395_4_gram1_right 0 0 2 3 (79017094849231) true = box11395_4_gram5_right := by decide +kernel

private def box11395_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram5_left.bind (run row11395Orientation.signs 3 0x728582538273))).map Grid.toRows)
private def box11395_4_gram6_run0 : Option (Grid 12) := box11395_4_gram6_run0Rows.map Grid.ofRows
private theorem box11395_4_gram6_run0_eq : (box11395_4_gram5_left.bind (run row11395Orientation.signs 3 0x728582538273)) = box11395_4_gram6_run0 := by decide +kernel

private theorem box11395_4_gram6_run : box11395_4_gram5_left.bind (run row11395Orientation.signs 3 0x728582538273) = box11395_4_gram6_run0 :=
  box11395_4_gram6_run0_eq

private def box11395_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram6_run0 0 0 3 6 (15766255122785) false).map Grid.toRows)
private def box11395_4_gram6_left : Option (Grid 12) := box11395_4_gram6_leftRows.map Grid.ofRows
private theorem box11395_4_gram6_left_eq : splitChild? row11395Orientation.signs box11395_4_gram6_run0 0 0 3 6 (15766255122785) false = box11395_4_gram6_left := by decide +kernel

private def box11395_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram6_run0 0 0 3 6 (15766255122785) true).map Grid.toRows)
private def box11395_4_gram6_right : Option (Grid 12) := box11395_4_gram6_rightRows.map Grid.ofRows
private theorem box11395_4_gram6_right_eq : splitChild? row11395Orientation.signs box11395_4_gram6_run0 0 0 3 6 (15766255122785) true = box11395_4_gram6_right := by decide +kernel

private def box11395_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram6_left.bind (run row11395Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box11395_4_gram7_run0 : Option (Grid 12) := box11395_4_gram7_run0Rows.map Grid.ofRows
private theorem box11395_4_gram7_run0_eq : (box11395_4_gram6_left.bind (run row11395Orientation.signs 2 0x61306032)) = box11395_4_gram7_run0 := by decide +kernel

private theorem box11395_4_gram7_run : box11395_4_gram6_left.bind (run row11395Orientation.signs 2 0x61306032) = box11395_4_gram7_run0 :=
  box11395_4_gram7_run0_eq

private def box11395_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram7_run0 0 0 2 3 (48461017388570) false).map Grid.toRows)
private def box11395_4_gram7_left : Option (Grid 12) := box11395_4_gram7_leftRows.map Grid.ofRows
private theorem box11395_4_gram7_left_eq : splitChild? row11395Orientation.signs box11395_4_gram7_run0 0 0 2 3 (48461017388570) false = box11395_4_gram7_left := by decide +kernel

private def box11395_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram7_run0 0 0 2 3 (48461017388570) true).map Grid.toRows)
private def box11395_4_gram7_right : Option (Grid 12) := box11395_4_gram7_rightRows.map Grid.ofRows
private theorem box11395_4_gram7_right_eq : splitChild? row11395Orientation.signs box11395_4_gram7_run0 0 0 2 3 (48461017388570) true = box11395_4_gram7_right := by decide +kernel

private def box11395_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram7_left.bind (run row11395Orientation.signs 32 0x4031431040b84365b084b0724031b48064b9b4a9a475a583b263ba72b372b0724381a271b4807480a365b084a583b263b063b372a17240318170a365a583b263b372a362713270324381a27196b8a586b276a27672858163865376538253645265327132613260322130))).map Grid.toRows)
private def box11395_4_gram8_run0 : Option (Grid 12) := box11395_4_gram8_run0Rows.map Grid.ofRows
private theorem box11395_4_gram8_run0_eq : (box11395_4_gram7_left.bind (run row11395Orientation.signs 32 0x4031431040b84365b084b0724031b48064b9b4a9a475a583b263ba72b372b0724381a271b4807480a365b084a583b263b063b372a17240318170a365a583b263b372a362713270324381a27196b8a586b276a27672858163865376538253645265327132613260322130)) = box11395_4_gram8_run0 := by decide +kernel

private def box11395_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram8_run0.bind (run row11395Orientation.signs 21 0x4031431040b84365b084b0724031b48064b9b4a9a475a583b263ba72b372b0724381a271b4807480a365))).map Grid.toRows)
private def box11395_4_gram8_run32 : Option (Grid 12) := box11395_4_gram8_run32Rows.map Grid.ofRows
private theorem box11395_4_gram8_run32_eq : (box11395_4_gram8_run0.bind (run row11395Orientation.signs 21 0x4031431040b84365b084b0724031b48064b9b4a9a475a583b263ba72b372b0724381a271b4807480a365)) = box11395_4_gram8_run32 := by decide +kernel

private theorem box11395_4_gram8_run : box11395_4_gram7_left.bind (run row11395Orientation.signs 53 0x4031431040b84365b084b0724031b48064b9b4a9a475a583b263ba72b372b0724381a271b4807480a365b084a583b263b063b372a17240318170a365a583b263b372a362713270324381a27196b8a586b276a27672858163865376538253645265327132613260322130) = box11395_4_gram8_run32 :=
  run_from_eq row11395Orientation.signs 32 21 0x4031431040b84365b084b0724031b48064b9b4a9a475a583b263ba72b372b0724381a271b4807480a365b084a583b263b063b372a17240318170a365a583b263b372a362713270324381a27196b8a586b276a27672858163865376538253645265327132613260322130 box11395_4_gram8_run0_eq (box11395_4_gram8_run32_eq)

def box11395_4_gram8 : Tree 12 := .close 53 0x4031431040b84365b084b0724031b48064b9b4a9a475a583b263ba72b372b0724381a271b4807480a365b084a583b263b063b372a17240318170a365a583b263b372a362713270324381a27196b8a586b276a27672858163865376538253645265327132613260322130
private theorem box11395_4_gram8_checked : box11395_4_gram8.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box11395_4_gram8_run (by decide +kernel)

private def box11395_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_4_gram9_run0 : Option (Grid 12) := box11395_4_gram9_run0Rows.map Grid.ofRows
private theorem box11395_4_gram9_run0_eq : (box11395_4_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_4_gram9_run0 := by decide +kernel

private theorem box11395_4_gram9_run : box11395_4_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_4_gram9_run0 :=
  box11395_4_gram9_run0_eq

def box11395_4_gram9 : Tree 12 := .close 3 0x304140212130
private theorem box11395_4_gram9_checked : box11395_4_gram9.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box11395_4_gram9_run (by decide +kernel)

def box11395_4_gram7 : Tree 12 := .split 2 0x61306032 2 3 (48461017388570) box11395_4_gram8 box11395_4_gram9
private theorem box11395_4_gram7_checked : box11395_4_gram7.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box11395_4_gram7_run box11395_4_gram7_left_eq box11395_4_gram7_right_eq box11395_4_gram8_checked box11395_4_gram9_checked

private def box11395_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram6_right.bind (run row11395Orientation.signs 3 0xb27676536532))).map Grid.toRows)
private def box11395_4_gram10_run0 : Option (Grid 12) := box11395_4_gram10_run0Rows.map Grid.ofRows
private theorem box11395_4_gram10_run0_eq : (box11395_4_gram6_right.bind (run row11395Orientation.signs 3 0xb27676536532)) = box11395_4_gram10_run0 := by decide +kernel

private theorem box11395_4_gram10_run : box11395_4_gram6_right.bind (run row11395Orientation.signs 3 0xb27676536532) = box11395_4_gram10_run0 :=
  box11395_4_gram10_run0_eq

private def box11395_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram10_run0 0 0 2 3 (48461017388570) false).map Grid.toRows)
private def box11395_4_gram10_left : Option (Grid 12) := box11395_4_gram10_leftRows.map Grid.ofRows
private theorem box11395_4_gram10_left_eq : splitChild? row11395Orientation.signs box11395_4_gram10_run0 0 0 2 3 (48461017388570) false = box11395_4_gram10_left := by decide +kernel

private def box11395_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram10_run0 0 0 2 3 (48461017388570) true).map Grid.toRows)
private def box11395_4_gram10_right : Option (Grid 12) := box11395_4_gram10_rightRows.map Grid.ofRows
private theorem box11395_4_gram10_right_eq : splitChild? row11395Orientation.signs box11395_4_gram10_run0 0 0 2 3 (48461017388570) true = box11395_4_gram10_right := by decide +kernel

private def box11395_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram10_left.bind (run row11395Orientation.signs 32 0x50a4a084a0645064605464b3a5835073a453645370b2b372b072a062643240314310a4b943b842b840b8a365a384b08480b3a583b263b4534253ba72b372b072a27140314310a4b964b940b8b475a365b084a583b563b263ba72b372b0727480a365b263b3727132703296a7a5867285b26386538253b37265326032a2712130))).map Grid.toRows)
private def box11395_4_gram11_run0 : Option (Grid 12) := box11395_4_gram11_run0Rows.map Grid.ofRows
private theorem box11395_4_gram11_run0_eq : (box11395_4_gram10_left.bind (run row11395Orientation.signs 32 0x50a4a084a0645064605464b3a5835073a453645370b2b372b072a062643240314310a4b943b842b840b8a365a384b08480b3a583b263b4534253ba72b372b072a27140314310a4b964b940b8b475a365b084a583b563b263ba72b372b0727480a365b263b3727132703296a7a5867285b26386538253b37265326032a2712130)) = box11395_4_gram11_run0 := by decide +kernel

private def box11395_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram11_run0.bind (run row11395Orientation.signs 32 0x50a4a084a0645064605464b3a5835073a453645370b2b372b072a062643240314310a4b943b842b840b8a365a384b08480b3a583b263b4534253ba72b372b072))).map Grid.toRows)
private def box11395_4_gram11_run32 : Option (Grid 12) := box11395_4_gram11_run32Rows.map Grid.ofRows
private theorem box11395_4_gram11_run32_eq : (box11395_4_gram11_run0.bind (run row11395Orientation.signs 32 0x50a4a084a0645064605464b3a5835073a453645370b2b372b072a062643240314310a4b943b842b840b8a365a384b08480b3a583b263b4534253ba72b372b072)) = box11395_4_gram11_run32 := by decide +kernel

private theorem box11395_4_gram11_run : box11395_4_gram10_left.bind (run row11395Orientation.signs 64 0x50a4a084a0645064605464b3a5835073a453645370b2b372b072a062643240314310a4b943b842b840b8a365a384b08480b3a583b263b4534253ba72b372b072a27140314310a4b964b940b8b475a365b084a583b563b263ba72b372b0727480a365b263b3727132703296a7a5867285b26386538253b37265326032a2712130) = box11395_4_gram11_run32 :=
  run_from_eq row11395Orientation.signs 32 32 0x50a4a084a0645064605464b3a5835073a453645370b2b372b072a062643240314310a4b943b842b840b8a365a384b08480b3a583b263b4534253ba72b372b072a27140314310a4b964b940b8b475a365b084a583b563b263ba72b372b0727480a365b263b3727132703296a7a5867285b26386538253b37265326032a2712130 box11395_4_gram11_run0_eq (box11395_4_gram11_run32_eq)

def box11395_4_gram11 : Tree 12 := .close 64 0x50a4a084a0645064605464b3a5835073a453645370b2b372b072a062643240314310a4b943b842b840b8a365a384b08480b3a583b263b4534253ba72b372b072a27140314310a4b964b940b8b475a365b084a583b563b263ba72b372b0727480a365b263b3727132703296a7a5867285b26386538253b37265326032a2712130
private theorem box11395_4_gram11_checked : box11395_4_gram11.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box11395_4_gram11_run (by decide +kernel)

private def box11395_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram10_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_4_gram12_run0 : Option (Grid 12) := box11395_4_gram12_run0Rows.map Grid.ofRows
private theorem box11395_4_gram12_run0_eq : (box11395_4_gram10_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_4_gram12_run0 := by decide +kernel

private theorem box11395_4_gram12_run : box11395_4_gram10_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_4_gram12_run0 :=
  box11395_4_gram12_run0_eq

def box11395_4_gram12 : Tree 12 := .close 3 0x304140212130
private theorem box11395_4_gram12_checked : box11395_4_gram12.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box11395_4_gram12_run (by decide +kernel)

def box11395_4_gram10 : Tree 12 := .split 3 0xb27676536532 2 3 (48461017388570) box11395_4_gram11 box11395_4_gram12
private theorem box11395_4_gram10_checked : box11395_4_gram10.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box11395_4_gram10_run box11395_4_gram10_left_eq box11395_4_gram10_right_eq box11395_4_gram11_checked box11395_4_gram12_checked

def box11395_4_gram6 : Tree 12 := .split 3 0x728582538273 3 6 (15766255122785) box11395_4_gram7 box11395_4_gram10
private theorem box11395_4_gram6_checked : box11395_4_gram6.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box11395_4_gram6_run box11395_4_gram6_left_eq box11395_4_gram6_right_eq box11395_4_gram7_checked box11395_4_gram10_checked

private def box11395_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_4_gram13_run0 : Option (Grid 12) := box11395_4_gram13_run0Rows.map Grid.ofRows
private theorem box11395_4_gram13_run0_eq : (box11395_4_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_4_gram13_run0 := by decide +kernel

private theorem box11395_4_gram13_run : box11395_4_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_4_gram13_run0 :=
  box11395_4_gram13_run0_eq

def box11395_4_gram13 : Tree 12 := .close 3 0x304140212130
private theorem box11395_4_gram13_checked : box11395_4_gram13.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box11395_4_gram13_run (by decide +kernel)

def box11395_4_gram5 : Tree 12 := .split 0 0x0 2 3 (79017094849231) box11395_4_gram6 box11395_4_gram13
private theorem box11395_4_gram5_checked : box11395_4_gram5.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11395_4_gram5_run box11395_4_gram5_left_eq box11395_4_gram5_right_eq box11395_4_gram6_checked box11395_4_gram13_checked

def box11395_4_gram1 : Tree 12 := .split 0 0x0 3 6 (-22207506387293) box11395_4_gram2 box11395_4_gram5
private theorem box11395_4_gram1_checked : box11395_4_gram1.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11395_4_gram1_run box11395_4_gram1_left_eq box11395_4_gram1_right_eq box11395_4_gram2_checked box11395_4_gram5_checked

private theorem box11395_4_gram14_run : box11395_4_gram0_right.bind (run row11395Orientation.signs 0 0x0) = box11395_4_gram0_right :=
  run_from_zero row11395Orientation.signs 0 box11395_4_gram0_right

private def box11395_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram0_right 0 0 3 6 (129687539653020) false).map Grid.toRows)
private def box11395_4_gram14_left : Option (Grid 12) := box11395_4_gram14_leftRows.map Grid.ofRows
private theorem box11395_4_gram14_left_eq : splitChild? row11395Orientation.signs box11395_4_gram0_right 0 0 3 6 (129687539653020) false = box11395_4_gram14_left := by decide +kernel

private def box11395_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram0_right 0 0 3 6 (129687539653020) true).map Grid.toRows)
private def box11395_4_gram14_right : Option (Grid 12) := box11395_4_gram14_rightRows.map Grid.ofRows
private theorem box11395_4_gram14_right_eq : splitChild? row11395Orientation.signs box11395_4_gram0_right 0 0 3 6 (129687539653020) true = box11395_4_gram14_right := by decide +kernel

private theorem box11395_4_gram15_run : box11395_4_gram14_left.bind (run row11395Orientation.signs 0 0x0) = box11395_4_gram14_left :=
  run_from_zero row11395Orientation.signs 0 box11395_4_gram14_left

private def box11395_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram14_left 0 0 2 3 (79017094849231) false).map Grid.toRows)
private def box11395_4_gram15_left : Option (Grid 12) := box11395_4_gram15_leftRows.map Grid.ofRows
private theorem box11395_4_gram15_left_eq : splitChild? row11395Orientation.signs box11395_4_gram14_left 0 0 2 3 (79017094849231) false = box11395_4_gram15_left := by decide +kernel

private def box11395_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram14_left 0 0 2 3 (79017094849231) true).map Grid.toRows)
private def box11395_4_gram15_right : Option (Grid 12) := box11395_4_gram15_rightRows.map Grid.ofRows
private theorem box11395_4_gram15_right_eq : splitChild? row11395Orientation.signs box11395_4_gram14_left 0 0 2 3 (79017094849231) true = box11395_4_gram15_right := by decide +kernel

private def box11395_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram15_left.bind (run row11395Orientation.signs 5 0x65827285825386738273))).map Grid.toRows)
private def box11395_4_gram16_run0 : Option (Grid 12) := box11395_4_gram16_run0Rows.map Grid.ofRows
private theorem box11395_4_gram16_run0_eq : (box11395_4_gram15_left.bind (run row11395Orientation.signs 5 0x65827285825386738273)) = box11395_4_gram16_run0 := by decide +kernel

private theorem box11395_4_gram16_run : box11395_4_gram15_left.bind (run row11395Orientation.signs 5 0x65827285825386738273) = box11395_4_gram16_run0 :=
  box11395_4_gram16_run0_eq

private def box11395_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram16_run0 0 0 3 6 (91713778142942) false).map Grid.toRows)
private def box11395_4_gram16_left : Option (Grid 12) := box11395_4_gram16_leftRows.map Grid.ofRows
private theorem box11395_4_gram16_left_eq : splitChild? row11395Orientation.signs box11395_4_gram16_run0 0 0 3 6 (91713778142942) false = box11395_4_gram16_left := by decide +kernel

private def box11395_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram16_run0 0 0 3 6 (91713778142942) true).map Grid.toRows)
private def box11395_4_gram16_right : Option (Grid 12) := box11395_4_gram16_rightRows.map Grid.ofRows
private theorem box11395_4_gram16_right_eq : splitChild? row11395Orientation.signs box11395_4_gram16_run0 0 0 3 6 (91713778142942) true = box11395_4_gram16_right := by decide +kernel

private def box11395_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram16_left.bind (run row11395Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37676536532))).map Grid.toRows)
private def box11395_4_gram17_run0 : Option (Grid 12) := box11395_4_gram17_run0Rows.map Grid.ofRows
private theorem box11395_4_gram17_run0_eq : (box11395_4_gram16_left.bind (run row11395Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37676536532)) = box11395_4_gram17_run0 := by decide +kernel

private theorem box11395_4_gram17_run : box11395_4_gram16_left.bind (run row11395Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37676536532) = box11395_4_gram17_run0 :=
  box11395_4_gram17_run0_eq

private def box11395_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram17_run0 0 0 2 3 (48461017388570) false).map Grid.toRows)
private def box11395_4_gram17_left : Option (Grid 12) := box11395_4_gram17_leftRows.map Grid.ofRows
private theorem box11395_4_gram17_left_eq : splitChild? row11395Orientation.signs box11395_4_gram17_run0 0 0 2 3 (48461017388570) false = box11395_4_gram17_left := by decide +kernel

private def box11395_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram17_run0 0 0 2 3 (48461017388570) true).map Grid.toRows)
private def box11395_4_gram17_right : Option (Grid 12) := box11395_4_gram17_rightRows.map Grid.ofRows
private theorem box11395_4_gram17_right_eq : splitChild? row11395Orientation.signs box11395_4_gram17_run0 0 0 2 3 (48461017388570) true = box11395_4_gram17_right := by decide +kernel

private def box11395_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram17_left.bind (run row11395Orientation.signs 32 0x4031431043b840b8b4758475746564b37453645376b2b372b072b4327432431064a943b842b840b8b08480b3b263b4534253b572b372b0724031b4804310a4b940b8b563b263ba72b372b0727032b4807285b084b263b0638253b372b07264526532))).map Grid.toRows)
private def box11395_4_gram18_run0 : Option (Grid 12) := box11395_4_gram18_run0Rows.map Grid.ofRows
private theorem box11395_4_gram18_run0_eq : (box11395_4_gram17_left.bind (run row11395Orientation.signs 32 0x4031431043b840b8b4758475746564b37453645376b2b372b072b4327432431064a943b842b840b8b08480b3b263b4534253b572b372b0724031b4804310a4b940b8b563b263ba72b372b0727032b4807285b084b263b0638253b372b07264526532)) = box11395_4_gram18_run0 := by decide +kernel

private def box11395_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram18_run0.bind (run row11395Orientation.signs 17 0x4031431043b840b8b4758475746564b37453645376b2b372b072b4327432431064a9))).map Grid.toRows)
private def box11395_4_gram18_run32 : Option (Grid 12) := box11395_4_gram18_run32Rows.map Grid.ofRows
private theorem box11395_4_gram18_run32_eq : (box11395_4_gram18_run0.bind (run row11395Orientation.signs 17 0x4031431043b840b8b4758475746564b37453645376b2b372b072b4327432431064a9)) = box11395_4_gram18_run32 := by decide +kernel

private theorem box11395_4_gram18_run : box11395_4_gram17_left.bind (run row11395Orientation.signs 49 0x4031431043b840b8b4758475746564b37453645376b2b372b072b4327432431064a943b842b840b8b08480b3b263b4534253b572b372b0724031b4804310a4b940b8b563b263ba72b372b0727032b4807285b084b263b0638253b372b07264526532) = box11395_4_gram18_run32 :=
  run_from_eq row11395Orientation.signs 32 17 0x4031431043b840b8b4758475746564b37453645376b2b372b072b4327432431064a943b842b840b8b08480b3b263b4534253b572b372b0724031b4804310a4b940b8b563b263ba72b372b0727032b4807285b084b263b0638253b372b07264526532 box11395_4_gram18_run0_eq (box11395_4_gram18_run32_eq)

def box11395_4_gram18 : Tree 12 := .close 49 0x4031431043b840b8b4758475746564b37453645376b2b372b072b4327432431064a943b842b840b8b08480b3b263b4534253b572b372b0724031b4804310a4b940b8b563b263ba72b372b0727032b4807285b084b263b0638253b372b07264526532
private theorem box11395_4_gram18_checked : box11395_4_gram18.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box11395_4_gram18_run (by decide +kernel)

private def box11395_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram17_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_4_gram19_run0 : Option (Grid 12) := box11395_4_gram19_run0Rows.map Grid.ofRows
private theorem box11395_4_gram19_run0_eq : (box11395_4_gram17_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_4_gram19_run0 := by decide +kernel

private theorem box11395_4_gram19_run : box11395_4_gram17_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_4_gram19_run0 :=
  box11395_4_gram19_run0_eq

def box11395_4_gram19 : Tree 12 := .close 3 0x304140212130
private theorem box11395_4_gram19_checked : box11395_4_gram19.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box11395_4_gram19_run (by decide +kernel)

def box11395_4_gram17 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37676536532 2 3 (48461017388570) box11395_4_gram18 box11395_4_gram19
private theorem box11395_4_gram17_checked : box11395_4_gram17.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box11395_4_gram17_run box11395_4_gram17_left_eq box11395_4_gram17_right_eq box11395_4_gram18_checked box11395_4_gram19_checked

private def box11395_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram16_right.bind (run row11395Orientation.signs 5 0xb2767653653265727632))).map Grid.toRows)
private def box11395_4_gram20_run0 : Option (Grid 12) := box11395_4_gram20_run0Rows.map Grid.ofRows
private theorem box11395_4_gram20_run0_eq : (box11395_4_gram16_right.bind (run row11395Orientation.signs 5 0xb2767653653265727632)) = box11395_4_gram20_run0 := by decide +kernel

private theorem box11395_4_gram20_run : box11395_4_gram16_right.bind (run row11395Orientation.signs 5 0xb2767653653265727632) = box11395_4_gram20_run0 :=
  box11395_4_gram20_run0_eq

private def box11395_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram20_run0 0 0 2 3 (48461017388570) false).map Grid.toRows)
private def box11395_4_gram20_left : Option (Grid 12) := box11395_4_gram20_leftRows.map Grid.ofRows
private theorem box11395_4_gram20_left_eq : splitChild? row11395Orientation.signs box11395_4_gram20_run0 0 0 2 3 (48461017388570) false = box11395_4_gram20_left := by decide +kernel

private def box11395_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram20_run0 0 0 2 3 (48461017388570) true).map Grid.toRows)
private def box11395_4_gram20_right : Option (Grid 12) := box11395_4_gram20_rightRows.map Grid.ofRows
private theorem box11395_4_gram20_right_eq : splitChild? row11395Orientation.signs box11395_4_gram20_run0 0 0 2 3 (48461017388570) true = box11395_4_gram20_right := by decide +kernel

private def box11395_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram20_left.bind (run row11395Orientation.signs 9 0x32b6b273b372b3627285b2638253b372b362))).map Grid.toRows)
private def box11395_4_gram21_run0 : Option (Grid 12) := box11395_4_gram21_run0Rows.map Grid.ofRows
private theorem box11395_4_gram21_run0_eq : (box11395_4_gram20_left.bind (run row11395Orientation.signs 9 0x32b6b273b372b3627285b2638253b372b362)) = box11395_4_gram21_run0 := by decide +kernel

private theorem box11395_4_gram21_run : box11395_4_gram20_left.bind (run row11395Orientation.signs 9 0x32b6b273b372b3627285b2638253b372b362) = box11395_4_gram21_run0 :=
  box11395_4_gram21_run0_eq

def box11395_4_gram21 : Tree 12 := .close 9 0x32b6b273b372b3627285b2638253b372b362
private theorem box11395_4_gram21_checked : box11395_4_gram21.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box11395_4_gram21_run (by decide +kernel)

private def box11395_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram20_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_4_gram22_run0 : Option (Grid 12) := box11395_4_gram22_run0Rows.map Grid.ofRows
private theorem box11395_4_gram22_run0_eq : (box11395_4_gram20_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_4_gram22_run0 := by decide +kernel

private theorem box11395_4_gram22_run : box11395_4_gram20_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_4_gram22_run0 :=
  box11395_4_gram22_run0_eq

def box11395_4_gram22 : Tree 12 := .close 3 0x304140212130
private theorem box11395_4_gram22_checked : box11395_4_gram22.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box11395_4_gram22_run (by decide +kernel)

def box11395_4_gram20 : Tree 12 := .split 5 0xb2767653653265727632 2 3 (48461017388570) box11395_4_gram21 box11395_4_gram22
private theorem box11395_4_gram20_checked : box11395_4_gram20.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box11395_4_gram20_run box11395_4_gram20_left_eq box11395_4_gram20_right_eq box11395_4_gram21_checked box11395_4_gram22_checked

def box11395_4_gram16 : Tree 12 := .split 5 0x65827285825386738273 3 6 (91713778142942) box11395_4_gram17 box11395_4_gram20
private theorem box11395_4_gram16_checked : box11395_4_gram16.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box11395_4_gram16_run box11395_4_gram16_left_eq box11395_4_gram16_right_eq box11395_4_gram17_checked box11395_4_gram20_checked

private def box11395_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram15_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_4_gram23_run0 : Option (Grid 12) := box11395_4_gram23_run0Rows.map Grid.ofRows
private theorem box11395_4_gram23_run0_eq : (box11395_4_gram15_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_4_gram23_run0 := by decide +kernel

private theorem box11395_4_gram23_run : box11395_4_gram15_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_4_gram23_run0 :=
  box11395_4_gram23_run0_eq

def box11395_4_gram23 : Tree 12 := .close 3 0x304140212130
private theorem box11395_4_gram23_checked : box11395_4_gram23.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box11395_4_gram23_run (by decide +kernel)

def box11395_4_gram15 : Tree 12 := .split 0 0x0 2 3 (79017094849231) box11395_4_gram16 box11395_4_gram23
private theorem box11395_4_gram15_checked : box11395_4_gram15.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box11395_4_gram15_run box11395_4_gram15_left_eq box11395_4_gram15_right_eq box11395_4_gram16_checked box11395_4_gram23_checked

private theorem box11395_4_gram24_run : box11395_4_gram14_right.bind (run row11395Orientation.signs 0 0x0) = box11395_4_gram14_right :=
  run_from_zero row11395Orientation.signs 0 box11395_4_gram14_right

private def box11395_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram14_right 0 0 2 3 (79017094849231) false).map Grid.toRows)
private def box11395_4_gram24_left : Option (Grid 12) := box11395_4_gram24_leftRows.map Grid.ofRows
private theorem box11395_4_gram24_left_eq : splitChild? row11395Orientation.signs box11395_4_gram14_right 0 0 2 3 (79017094849231) false = box11395_4_gram24_left := by decide +kernel

private def box11395_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram14_right 0 0 2 3 (79017094849231) true).map Grid.toRows)
private def box11395_4_gram24_right : Option (Grid 12) := box11395_4_gram24_rightRows.map Grid.ofRows
private theorem box11395_4_gram24_right_eq : splitChild? row11395Orientation.signs box11395_4_gram14_right 0 0 2 3 (79017094849231) true = box11395_4_gram24_right := by decide +kernel

private def box11395_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram24_left.bind (run row11395Orientation.signs 3 0x825382736032))).map Grid.toRows)
private def box11395_4_gram25_run0 : Option (Grid 12) := box11395_4_gram25_run0Rows.map Grid.ofRows
private theorem box11395_4_gram25_run0_eq : (box11395_4_gram24_left.bind (run row11395Orientation.signs 3 0x825382736032)) = box11395_4_gram25_run0 := by decide +kernel

private theorem box11395_4_gram25_run : box11395_4_gram24_left.bind (run row11395Orientation.signs 3 0x825382736032) = box11395_4_gram25_run0 :=
  box11395_4_gram25_run0_eq

private def box11395_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram25_run0 0 0 3 6 (167661301163098) false).map Grid.toRows)
private def box11395_4_gram25_left : Option (Grid 12) := box11395_4_gram25_leftRows.map Grid.ofRows
private theorem box11395_4_gram25_left_eq : splitChild? row11395Orientation.signs box11395_4_gram25_run0 0 0 3 6 (167661301163098) false = box11395_4_gram25_left := by decide +kernel

private def box11395_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram25_run0 0 0 3 6 (167661301163098) true).map Grid.toRows)
private def box11395_4_gram25_right : Option (Grid 12) := box11395_4_gram25_rightRows.map Grid.ofRows
private theorem box11395_4_gram25_right_eq : splitChild? row11395Orientation.signs box11395_4_gram25_run0 0 0 3 6 (167661301163098) true = box11395_4_gram25_right := by decide +kernel

private def box11395_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram25_left.bind (run row11395Orientation.signs 2 0xb2767632))).map Grid.toRows)
private def box11395_4_gram26_run0 : Option (Grid 12) := box11395_4_gram26_run0Rows.map Grid.ofRows
private theorem box11395_4_gram26_run0_eq : (box11395_4_gram25_left.bind (run row11395Orientation.signs 2 0xb2767632)) = box11395_4_gram26_run0 := by decide +kernel

private theorem box11395_4_gram26_run : box11395_4_gram25_left.bind (run row11395Orientation.signs 2 0xb2767632) = box11395_4_gram26_run0 :=
  box11395_4_gram26_run0_eq

private def box11395_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram26_run0 0 0 2 3 (48461017388570) false).map Grid.toRows)
private def box11395_4_gram26_left : Option (Grid 12) := box11395_4_gram26_leftRows.map Grid.ofRows
private theorem box11395_4_gram26_left_eq : splitChild? row11395Orientation.signs box11395_4_gram26_run0 0 0 2 3 (48461017388570) false = box11395_4_gram26_left := by decide +kernel

private def box11395_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_4_gram26_run0 0 0 2 3 (48461017388570) true).map Grid.toRows)
private def box11395_4_gram26_right : Option (Grid 12) := box11395_4_gram26_rightRows.map Grid.ofRows
private theorem box11395_4_gram26_right_eq : splitChild? row11395Orientation.signs box11395_4_gram26_run0 0 0 2 3 (48461017388570) true = box11395_4_gram26_right := by decide +kernel

private def box11395_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram26_left.bind (run row11395Orientation.signs 4 0x32b6b2737253b362))).map Grid.toRows)
private def box11395_4_gram27_run0 : Option (Grid 12) := box11395_4_gram27_run0Rows.map Grid.ofRows
private theorem box11395_4_gram27_run0_eq : (box11395_4_gram26_left.bind (run row11395Orientation.signs 4 0x32b6b2737253b362)) = box11395_4_gram27_run0 := by decide +kernel

private theorem box11395_4_gram27_run : box11395_4_gram26_left.bind (run row11395Orientation.signs 4 0x32b6b2737253b362) = box11395_4_gram27_run0 :=
  box11395_4_gram27_run0_eq

def box11395_4_gram27 : Tree 12 := .close 4 0x32b6b2737253b362
private theorem box11395_4_gram27_checked : box11395_4_gram27.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box11395_4_gram27_run (by decide +kernel)

private def box11395_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram26_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_4_gram28_run0 : Option (Grid 12) := box11395_4_gram28_run0Rows.map Grid.ofRows
private theorem box11395_4_gram28_run0_eq : (box11395_4_gram26_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_4_gram28_run0 := by decide +kernel

private theorem box11395_4_gram28_run : box11395_4_gram26_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_4_gram28_run0 :=
  box11395_4_gram28_run0_eq

def box11395_4_gram28 : Tree 12 := .close 3 0x304140212130
private theorem box11395_4_gram28_checked : box11395_4_gram28.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box11395_4_gram28_run (by decide +kernel)

def box11395_4_gram26 : Tree 12 := .split 2 0xb2767632 2 3 (48461017388570) box11395_4_gram27 box11395_4_gram28
private theorem box11395_4_gram26_checked : box11395_4_gram26.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box11395_4_gram26_run box11395_4_gram26_left_eq box11395_4_gram26_right_eq box11395_4_gram27_checked box11395_4_gram28_checked

private def box11395_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram25_right.bind (run row11395Orientation.signs 5 0x82656583865365828630))).map Grid.toRows)
private def box11395_4_gram29_run0 : Option (Grid 12) := box11395_4_gram29_run0Rows.map Grid.ofRows
private theorem box11395_4_gram29_run0_eq : (box11395_4_gram25_right.bind (run row11395Orientation.signs 5 0x82656583865365828630)) = box11395_4_gram29_run0 := by decide +kernel

private theorem box11395_4_gram29_run : box11395_4_gram25_right.bind (run row11395Orientation.signs 5 0x82656583865365828630) = box11395_4_gram29_run0 :=
  box11395_4_gram29_run0_eq

def box11395_4_gram29 : Tree 12 := .close 5 0x82656583865365828630
private theorem box11395_4_gram29_checked : box11395_4_gram29.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box11395_4_gram29_run (by decide +kernel)

def box11395_4_gram25 : Tree 12 := .split 3 0x825382736032 3 6 (167661301163098) box11395_4_gram26 box11395_4_gram29
private theorem box11395_4_gram25_checked : box11395_4_gram25.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box11395_4_gram25_run box11395_4_gram25_left_eq box11395_4_gram25_right_eq box11395_4_gram26_checked box11395_4_gram29_checked

private def box11395_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_4_gram24_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_4_gram30_run0 : Option (Grid 12) := box11395_4_gram30_run0Rows.map Grid.ofRows
private theorem box11395_4_gram30_run0_eq : (box11395_4_gram24_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_4_gram30_run0 := by decide +kernel

private theorem box11395_4_gram30_run : box11395_4_gram24_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_4_gram30_run0 :=
  box11395_4_gram30_run0_eq

def box11395_4_gram30 : Tree 12 := .close 3 0x304140212130
private theorem box11395_4_gram30_checked : box11395_4_gram30.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box11395_4_gram30_run (by decide +kernel)

def box11395_4_gram24 : Tree 12 := .split 0 0x0 2 3 (79017094849231) box11395_4_gram25 box11395_4_gram30
private theorem box11395_4_gram24_checked : box11395_4_gram24.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box11395_4_gram24_run box11395_4_gram24_left_eq box11395_4_gram24_right_eq box11395_4_gram25_checked box11395_4_gram30_checked

def box11395_4_gram14 : Tree 12 := .split 0 0x0 3 6 (129687539653020) box11395_4_gram15 box11395_4_gram24
private theorem box11395_4_gram14_checked : box11395_4_gram14.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11395_4_gram14_run box11395_4_gram14_left_eq box11395_4_gram14_right_eq box11395_4_gram15_checked box11395_4_gram24_checked

def box11395_4_gram0 : Tree 12 := .split 8 0x403132704381a1834253814363724381 3 6 (53740016632864) box11395_4_gram1 box11395_4_gram14
private theorem box11395_4_gram0_checked : box11395_4_gram0.checkToFrom row11395Orientation.signs (fun _ => false) box11395_4_start = true :=
  Tree.checkToFrom_split_eq box11395_4_gram0_run box11395_4_gram0_left_eq box11395_4_gram0_right_eq box11395_4_gram1_checked box11395_4_gram14_checked

def box11395_4 : CoherenceTree 12 := .box box11395_4_gram0

theorem box11395_4_checked : box11395_4.withAngles row11395Pattern row11395Orientation.signs row11395Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11395Pattern) (s := row11395Orientation.signs) (cuts := row11395Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11395_4_gram0)
    box11395_4_start_eq box11395_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
