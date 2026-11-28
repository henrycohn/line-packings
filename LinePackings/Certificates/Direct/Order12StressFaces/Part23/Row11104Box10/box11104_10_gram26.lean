module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box10.Bounds

/-! # Gram checks for row 11104 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_10_gram26_run : box11104_10_gram2_right.bind (run row11104Orientation.signs 0 0x0) = box11104_10_gram2_right :=
  run_from_zero row11104Orientation.signs 0 box11104_10_gram2_right

private def box11104_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram2_right 0 0 3 4 (64032788332378) false).map Grid.toRows)
private def box11104_10_gram26_left : Option (Grid 12) := box11104_10_gram26_leftRows.map Grid.ofRows
private theorem box11104_10_gram26_left_eq : splitChild? row11104Orientation.signs box11104_10_gram2_right 0 0 3 4 (64032788332378) false = box11104_10_gram26_left := by decide +kernel

private def box11104_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram2_right 0 0 3 4 (64032788332378) true).map Grid.toRows)
private def box11104_10_gram26_right : Option (Grid 12) := box11104_10_gram26_rightRows.map Grid.ofRows
private theorem box11104_10_gram26_right_eq : splitChild? row11104Orientation.signs box11104_10_gram2_right 0 0 3 4 (64032788332378) true = box11104_10_gram26_right := by decide +kernel

private def box11104_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram26_left.bind (run row11104Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11104_10_gram27_run0 : Option (Grid 12) := box11104_10_gram27_run0Rows.map Grid.ofRows
private theorem box11104_10_gram27_run0_eq : (box11104_10_gram26_left.bind (run row11104Orientation.signs 3 0x321021404031)) = box11104_10_gram27_run0 := by decide +kernel

private theorem box11104_10_gram27_run : box11104_10_gram26_left.bind (run row11104Orientation.signs 3 0x321021404031) = box11104_10_gram27_run0 :=
  box11104_10_gram27_run0_eq

private def box11104_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram27_run0 0 0 3 6 (90305460536322) false).map Grid.toRows)
private def box11104_10_gram27_left : Option (Grid 12) := box11104_10_gram27_leftRows.map Grid.ofRows
private theorem box11104_10_gram27_left_eq : splitChild? row11104Orientation.signs box11104_10_gram27_run0 0 0 3 6 (90305460536322) false = box11104_10_gram27_left := by decide +kernel

private def box11104_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram27_run0 0 0 3 6 (90305460536322) true).map Grid.toRows)
private def box11104_10_gram27_right : Option (Grid 12) := box11104_10_gram27_rightRows.map Grid.ofRows
private theorem box11104_10_gram27_right_eq : splitChild? row11104Orientation.signs box11104_10_gram27_run0 0 0 3 6 (90305460536322) true = box11104_10_gram27_right := by decide +kernel

private theorem box11104_10_gram28_run : box11104_10_gram27_left.bind (run row11104Orientation.signs 0 0x0) = box11104_10_gram27_left :=
  run_from_zero row11104Orientation.signs 0 box11104_10_gram27_left

private def box11104_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram27_left 0 0 3 4 (44219253598314) false).map Grid.toRows)
private def box11104_10_gram28_left : Option (Grid 12) := box11104_10_gram28_leftRows.map Grid.ofRows
private theorem box11104_10_gram28_left_eq : splitChild? row11104Orientation.signs box11104_10_gram27_left 0 0 3 4 (44219253598314) false = box11104_10_gram28_left := by decide +kernel

private def box11104_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram27_left 0 0 3 4 (44219253598314) true).map Grid.toRows)
private def box11104_10_gram28_right : Option (Grid 12) := box11104_10_gram28_rightRows.map Grid.ofRows
private theorem box11104_10_gram28_right_eq : splitChild? row11104Orientation.signs box11104_10_gram27_left 0 0 3 4 (44219253598314) true = box11104_10_gram28_right := by decide +kernel

private def box11104_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram28_left.bind (run row11104Orientation.signs 2 0x65434031))).map Grid.toRows)
private def box11104_10_gram29_run0 : Option (Grid 12) := box11104_10_gram29_run0Rows.map Grid.ofRows
private theorem box11104_10_gram29_run0_eq : (box11104_10_gram28_left.bind (run row11104Orientation.signs 2 0x65434031)) = box11104_10_gram29_run0 := by decide +kernel

private theorem box11104_10_gram29_run : box11104_10_gram28_left.bind (run row11104Orientation.signs 2 0x65434031) = box11104_10_gram29_run0 :=
  box11104_10_gram29_run0_eq

private def box11104_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram29_run0 0 0 3 6 (79322170257643) false).map Grid.toRows)
private def box11104_10_gram29_left : Option (Grid 12) := box11104_10_gram29_leftRows.map Grid.ofRows
private theorem box11104_10_gram29_left_eq : splitChild? row11104Orientation.signs box11104_10_gram29_run0 0 0 3 6 (79322170257643) false = box11104_10_gram29_left := by decide +kernel

private def box11104_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram29_run0 0 0 3 6 (79322170257643) true).map Grid.toRows)
private def box11104_10_gram29_right : Option (Grid 12) := box11104_10_gram29_rightRows.map Grid.ofRows
private theorem box11104_10_gram29_right_eq : splitChild? row11104Orientation.signs box11104_10_gram29_run0 0 0 3 6 (79322170257643) true = box11104_10_gram29_right := by decide +kernel

private def box11104_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram29_left.bind (run row11104Orientation.signs 12 0xa376a6747463726374307063653260313260614360436031))).map Grid.toRows)
private def box11104_10_gram30_run0 : Option (Grid 12) := box11104_10_gram30_run0Rows.map Grid.ofRows
private theorem box11104_10_gram30_run0_eq : (box11104_10_gram29_left.bind (run row11104Orientation.signs 12 0xa376a6747463726374307063653260313260614360436031)) = box11104_10_gram30_run0 := by decide +kernel

private theorem box11104_10_gram30_run : box11104_10_gram29_left.bind (run row11104Orientation.signs 12 0xa376a6747463726374307063653260313260614360436031) = box11104_10_gram30_run0 :=
  box11104_10_gram30_run0_eq

private def box11104_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram30_run0 0 0 3 4 (34312486231282) false).map Grid.toRows)
private def box11104_10_gram30_left : Option (Grid 12) := box11104_10_gram30_leftRows.map Grid.ofRows
private theorem box11104_10_gram30_left_eq : splitChild? row11104Orientation.signs box11104_10_gram30_run0 0 0 3 4 (34312486231282) false = box11104_10_gram30_left := by decide +kernel

private def box11104_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram30_run0 0 0 3 4 (34312486231282) true).map Grid.toRows)
private def box11104_10_gram30_right : Option (Grid 12) := box11104_10_gram30_rightRows.map Grid.ofRows
private theorem box11104_10_gram30_right_eq : splitChild? row11104Orientation.signs box11104_10_gram30_run0 0 0 3 4 (34312486231282) true = box11104_10_gram30_right := by decide +kernel

private def box11104_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram30_left.bind (run row11104Orientation.signs 32 0xa254a2435432324054ba42a5a365b483b57375635463a643a24365323260a376407675a454a3849354634263a64365326031752132602140a7b9b397a376a39497649364746371635163a643754361436043a3414031))).map Grid.toRows)
private def box11104_10_gram31_run0 : Option (Grid 12) := box11104_10_gram31_run0Rows.map Grid.ofRows
private theorem box11104_10_gram31_run0_eq : (box11104_10_gram30_left.bind (run row11104Orientation.signs 32 0xa254a2435432324054ba42a5a365b483b57375635463a643a24365323260a376407675a454a3849354634263a64365326031752132602140a7b9b397a376a39497649364746371635163a643754361436043a3414031)) = box11104_10_gram31_run0 := by decide +kernel

private def box11104_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram31_run0.bind (run row11104Orientation.signs 11 0xa254a2435432324054ba42a5a365b483b57375635463))).map Grid.toRows)
private def box11104_10_gram31_run32 : Option (Grid 12) := box11104_10_gram31_run32Rows.map Grid.ofRows
private theorem box11104_10_gram31_run32_eq : (box11104_10_gram31_run0.bind (run row11104Orientation.signs 11 0xa254a2435432324054ba42a5a365b483b57375635463)) = box11104_10_gram31_run32 := by decide +kernel

private theorem box11104_10_gram31_run : box11104_10_gram30_left.bind (run row11104Orientation.signs 43 0xa254a2435432324054ba42a5a365b483b57375635463a643a24365323260a376407675a454a3849354634263a64365326031752132602140a7b9b397a376a39497649364746371635163a643754361436043a3414031) = box11104_10_gram31_run32 :=
  run_from_eq row11104Orientation.signs 32 11 0xa254a2435432324054ba42a5a365b483b57375635463a643a24365323260a376407675a454a3849354634263a64365326031752132602140a7b9b397a376a39497649364746371635163a643754361436043a3414031 box11104_10_gram31_run0_eq (box11104_10_gram31_run32_eq)

def box11104_10_gram31 : Tree 12 := .close 43 0xa254a2435432324054ba42a5a365b483b57375635463a643a24365323260a376407675a454a3849354634263a64365326031752132602140a7b9b397a376a39497649364746371635163a643754361436043a3414031
private theorem box11104_10_gram31_checked : box11104_10_gram31.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box11104_10_gram31_run (by decide +kernel)

private def box11104_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram30_right.bind (run row11104Orientation.signs 11 0x75a454a37563546375626532a3413240a16474634031))).map Grid.toRows)
private def box11104_10_gram32_run0 : Option (Grid 12) := box11104_10_gram32_run0Rows.map Grid.ofRows
private theorem box11104_10_gram32_run0_eq : (box11104_10_gram30_right.bind (run row11104Orientation.signs 11 0x75a454a37563546375626532a3413240a16474634031)) = box11104_10_gram32_run0 := by decide +kernel

private theorem box11104_10_gram32_run : box11104_10_gram30_right.bind (run row11104Orientation.signs 11 0x75a454a37563546375626532a3413240a16474634031) = box11104_10_gram32_run0 :=
  box11104_10_gram32_run0_eq

def box11104_10_gram32 : Tree 12 := .close 11 0x75a454a37563546375626532a3413240a16474634031
private theorem box11104_10_gram32_checked : box11104_10_gram32.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram32_run (by decide +kernel)

def box11104_10_gram30 : Tree 12 := .split 12 0xa376a6747463726374307063653260313260614360436031 3 4 (34312486231282) box11104_10_gram31 box11104_10_gram32
private theorem box11104_10_gram30_checked : box11104_10_gram30.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram30_run box11104_10_gram30_left_eq box11104_10_gram30_right_eq box11104_10_gram31_checked box11104_10_gram32_checked

private def box11104_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram29_right.bind (run row11104Orientation.signs 3 0x706360436031))).map Grid.toRows)
private def box11104_10_gram33_run0 : Option (Grid 12) := box11104_10_gram33_run0Rows.map Grid.ofRows
private theorem box11104_10_gram33_run0_eq : (box11104_10_gram29_right.bind (run row11104Orientation.signs 3 0x706360436031)) = box11104_10_gram33_run0 := by decide +kernel

private theorem box11104_10_gram33_run : box11104_10_gram29_right.bind (run row11104Orientation.signs 3 0x706360436031) = box11104_10_gram33_run0 :=
  box11104_10_gram33_run0_eq

private def box11104_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram33_run0 0 0 3 4 (34312486231282) false).map Grid.toRows)
private def box11104_10_gram33_left : Option (Grid 12) := box11104_10_gram33_leftRows.map Grid.ofRows
private theorem box11104_10_gram33_left_eq : splitChild? row11104Orientation.signs box11104_10_gram33_run0 0 0 3 4 (34312486231282) false = box11104_10_gram33_left := by decide +kernel

private def box11104_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram33_run0 0 0 3 4 (34312486231282) true).map Grid.toRows)
private def box11104_10_gram33_right : Option (Grid 12) := box11104_10_gram33_rightRows.map Grid.ofRows
private theorem box11104_10_gram33_right_eq : splitChild? row11104Orientation.signs box11104_10_gram33_run0 0 0 3 4 (34312486231282) true = box11104_10_gram33_right := by decide +kernel

private def box11104_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram33_left.bind (run row11104Orientation.signs 25 0x804390317521a376b593849372635163a64395437543914332402140a7b9a376a67497649364746371636143a34140317430))).map Grid.toRows)
private def box11104_10_gram34_run0 : Option (Grid 12) := box11104_10_gram34_run0Rows.map Grid.ofRows
private theorem box11104_10_gram34_run0_eq : (box11104_10_gram33_left.bind (run row11104Orientation.signs 25 0x804390317521a376b593849372635163a64395437543914332402140a7b9a376a67497649364746371636143a34140317430)) = box11104_10_gram34_run0 := by decide +kernel

private theorem box11104_10_gram34_run : box11104_10_gram33_left.bind (run row11104Orientation.signs 25 0x804390317521a376b593849372635163a64395437543914332402140a7b9a376a67497649364746371636143a34140317430) = box11104_10_gram34_run0 :=
  box11104_10_gram34_run0_eq

private def box11104_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram34_run0 0 0 3 6 (84813815396982) false).map Grid.toRows)
private def box11104_10_gram34_left : Option (Grid 12) := box11104_10_gram34_leftRows.map Grid.ofRows
private theorem box11104_10_gram34_left_eq : splitChild? row11104Orientation.signs box11104_10_gram34_run0 0 0 3 6 (84813815396982) false = box11104_10_gram34_left := by decide +kernel

private def box11104_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram34_run0 0 0 3 6 (84813815396982) true).map Grid.toRows)
private def box11104_10_gram34_right : Option (Grid 12) := box11104_10_gram34_rightRows.map Grid.ofRows
private theorem box11104_10_gram34_right_eq : splitChild? row11104Orientation.signs box11104_10_gram34_run0 0 0 3 6 (84813815396982) true = box11104_10_gram34_right := by decide +kernel

private def box11104_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram34_left.bind (run row11104Orientation.signs 32 0x32a4a354a25454636532326054bab597537642a5a37575a454a3b48375635463a2436532a36160313260a7b9b397a376a76497649364a16474634263a643614360436031))).map Grid.toRows)
private def box11104_10_gram35_run0 : Option (Grid 12) := box11104_10_gram35_run0Rows.map Grid.ofRows
private theorem box11104_10_gram35_run0_eq : (box11104_10_gram34_left.bind (run row11104Orientation.signs 32 0x32a4a354a25454636532326054bab597537642a5a37575a454a3b48375635463a2436532a36160313260a7b9b397a376a76497649364a16474634263a643614360436031)) = box11104_10_gram35_run0 := by decide +kernel

private def box11104_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram35_run0.bind (run row11104Orientation.signs 2 0x32a4a354))).map Grid.toRows)
private def box11104_10_gram35_run32 : Option (Grid 12) := box11104_10_gram35_run32Rows.map Grid.ofRows
private theorem box11104_10_gram35_run32_eq : (box11104_10_gram35_run0.bind (run row11104Orientation.signs 2 0x32a4a354)) = box11104_10_gram35_run32 := by decide +kernel

private theorem box11104_10_gram35_run : box11104_10_gram34_left.bind (run row11104Orientation.signs 34 0x32a4a354a25454636532326054bab597537642a5a37575a454a3b48375635463a2436532a36160313260a7b9b397a376a76497649364a16474634263a643614360436031) = box11104_10_gram35_run32 :=
  run_from_eq row11104Orientation.signs 32 2 0x32a4a354a25454636532326054bab597537642a5a37575a454a3b48375635463a2436532a36160313260a7b9b397a376a76497649364a16474634263a643614360436031 box11104_10_gram35_run0_eq (box11104_10_gram35_run32_eq)

def box11104_10_gram35 : Tree 12 := .close 34 0x32a4a354a25454636532326054bab597537642a5a37575a454a3b48375635463a2436532a36160313260a7b9b397a376a76497649364a16474634263a643614360436031
private theorem box11104_10_gram35_checked : box11104_10_gram35.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box11104_10_gram35_run (by decide +kernel)

private def box11104_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram34_right.bind (run row11104Orientation.signs 32 0x65326571325151702170326072505340607575a47063405350626052653254bab4973265b483b5736573504354ba75b88493b483b5738763756372635163653260318790326075baa7b9b397a76497649364746370638643614360436031))).map Grid.toRows)
private def box11104_10_gram36_run0 : Option (Grid 12) := box11104_10_gram36_run0Rows.map Grid.ofRows
private theorem box11104_10_gram36_run0_eq : (box11104_10_gram34_right.bind (run row11104Orientation.signs 32 0x65326571325151702170326072505340607575a47063405350626052653254bab4973265b483b5736573504354ba75b88493b483b5738763756372635163653260318790326075baa7b9b397a76497649364746370638643614360436031)) = box11104_10_gram36_run0 := by decide +kernel

private def box11104_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram36_run0.bind (run row11104Orientation.signs 15 0x65326571325151702170326072505340607575a470634053506260526532))).map Grid.toRows)
private def box11104_10_gram36_run32 : Option (Grid 12) := box11104_10_gram36_run32Rows.map Grid.ofRows
private theorem box11104_10_gram36_run32_eq : (box11104_10_gram36_run0.bind (run row11104Orientation.signs 15 0x65326571325151702170326072505340607575a470634053506260526532)) = box11104_10_gram36_run32 := by decide +kernel

private theorem box11104_10_gram36_run : box11104_10_gram34_right.bind (run row11104Orientation.signs 47 0x65326571325151702170326072505340607575a47063405350626052653254bab4973265b483b5736573504354ba75b88493b483b5738763756372635163653260318790326075baa7b9b397a76497649364746370638643614360436031) = box11104_10_gram36_run32 :=
  run_from_eq row11104Orientation.signs 32 15 0x65326571325151702170326072505340607575a47063405350626052653254bab4973265b483b5736573504354ba75b88493b483b5738763756372635163653260318790326075baa7b9b397a76497649364746370638643614360436031 box11104_10_gram36_run0_eq (box11104_10_gram36_run32_eq)

def box11104_10_gram36 : Tree 12 := .close 47 0x65326571325151702170326072505340607575a47063405350626052653254bab4973265b483b5736573504354ba75b88493b483b5738763756372635163653260318790326075baa7b9b397a76497649364746370638643614360436031
private theorem box11104_10_gram36_checked : box11104_10_gram36.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram36_run (by decide +kernel)

def box11104_10_gram34 : Tree 12 := .split 25 0x804390317521a376b593849372635163a64395437543914332402140a7b9a376a67497649364746371636143a34140317430 3 6 (84813815396982) box11104_10_gram35 box11104_10_gram36
private theorem box11104_10_gram34_checked : box11104_10_gram34.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram34_run box11104_10_gram34_left_eq box11104_10_gram34_right_eq box11104_10_gram35_checked box11104_10_gram36_checked

private def box11104_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram33_right.bind (run row11104Orientation.signs 15 0x75a454a375637562653254323240a376a67474637263a341403132407430))).map Grid.toRows)
private def box11104_10_gram37_run0 : Option (Grid 12) := box11104_10_gram37_run0Rows.map Grid.ofRows
private theorem box11104_10_gram37_run0_eq : (box11104_10_gram33_right.bind (run row11104Orientation.signs 15 0x75a454a375637562653254323240a376a67474637263a341403132407430)) = box11104_10_gram37_run0 := by decide +kernel

private theorem box11104_10_gram37_run : box11104_10_gram33_right.bind (run row11104Orientation.signs 15 0x75a454a375637562653254323240a376a67474637263a341403132407430) = box11104_10_gram37_run0 :=
  box11104_10_gram37_run0_eq

def box11104_10_gram37 : Tree 12 := .close 15 0x75a454a375637562653254323240a376a67474637263a341403132407430
private theorem box11104_10_gram37_checked : box11104_10_gram37.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram37_run (by decide +kernel)

def box11104_10_gram33 : Tree 12 := .split 3 0x706360436031 3 4 (34312486231282) box11104_10_gram34 box11104_10_gram37
private theorem box11104_10_gram33_checked : box11104_10_gram33.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box11104_10_gram33_run box11104_10_gram33_left_eq box11104_10_gram33_right_eq box11104_10_gram34_checked box11104_10_gram37_checked

def box11104_10_gram29 : Tree 12 := .split 2 0x65434031 3 6 (79322170257643) box11104_10_gram30 box11104_10_gram33
private theorem box11104_10_gram29_checked : box11104_10_gram29.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram29_run box11104_10_gram29_left_eq box11104_10_gram29_right_eq box11104_10_gram30_checked box11104_10_gram33_checked

private def box11104_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram28_right.bind (run row11104Orientation.signs 21 0xa2537561a341a197a376a674a25474634263516391437562653254323240743093645463706360434031))).map Grid.toRows)
private def box11104_10_gram38_run0 : Option (Grid 12) := box11104_10_gram38_run0Rows.map Grid.ofRows
private theorem box11104_10_gram38_run0_eq : (box11104_10_gram28_right.bind (run row11104Orientation.signs 21 0xa2537561a341a197a376a674a25474634263516391437562653254323240743093645463706360434031)) = box11104_10_gram38_run0 := by decide +kernel

private theorem box11104_10_gram38_run : box11104_10_gram28_right.bind (run row11104Orientation.signs 21 0xa2537561a341a197a376a674a25474634263516391437562653254323240743093645463706360434031) = box11104_10_gram38_run0 :=
  box11104_10_gram38_run0_eq

private def box11104_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram38_run0 0 0 3 6 (79322170257643) false).map Grid.toRows)
private def box11104_10_gram38_left : Option (Grid 12) := box11104_10_gram38_leftRows.map Grid.ofRows
private theorem box11104_10_gram38_left_eq : splitChild? row11104Orientation.signs box11104_10_gram38_run0 0 0 3 6 (79322170257643) false = box11104_10_gram38_left := by decide +kernel

private def box11104_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram38_run0 0 0 3 6 (79322170257643) true).map Grid.toRows)
private def box11104_10_gram38_right : Option (Grid 12) := box11104_10_gram38_rightRows.map Grid.ofRows
private theorem box11104_10_gram38_right_eq : splitChild? row11104Orientation.signs box11104_10_gram38_run0 0 0 3 6 (79322170257643) true = box11104_10_gram38_right := by decide +kernel

private def box11104_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram38_left.bind (run row11104Orientation.signs 17 0x54a3a372a3425432a7b9a3765376a27575a4a76497647563746354637263a6536532))).map Grid.toRows)
private def box11104_10_gram39_run0 : Option (Grid 12) := box11104_10_gram39_run0Rows.map Grid.ofRows
private theorem box11104_10_gram39_run0_eq : (box11104_10_gram38_left.bind (run row11104Orientation.signs 17 0x54a3a372a3425432a7b9a3765376a27575a4a76497647563746354637263a6536532)) = box11104_10_gram39_run0 := by decide +kernel

private theorem box11104_10_gram39_run : box11104_10_gram38_left.bind (run row11104Orientation.signs 17 0x54a3a372a3425432a7b9a3765376a27575a4a76497647563746354637263a6536532) = box11104_10_gram39_run0 :=
  box11104_10_gram39_run0_eq

def box11104_10_gram39 : Tree 12 := .close 17 0x54a3a372a3425432a7b9a3765376a27575a4a76497647563746354637263a6536532
private theorem box11104_10_gram39_checked : box11104_10_gram39.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box11104_10_gram39_run (by decide +kernel)

private def box11104_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram38_right.bind (run row11104Orientation.signs 14 0xa543a3525432a3765376327575a4a674a27475637463546372634263))).map Grid.toRows)
private def box11104_10_gram40_run0 : Option (Grid 12) := box11104_10_gram40_run0Rows.map Grid.ofRows
private theorem box11104_10_gram40_run0_eq : (box11104_10_gram38_right.bind (run row11104Orientation.signs 14 0xa543a3525432a3765376327575a4a674a27475637463546372634263)) = box11104_10_gram40_run0 := by decide +kernel

private theorem box11104_10_gram40_run : box11104_10_gram38_right.bind (run row11104Orientation.signs 14 0xa543a3525432a3765376327575a4a674a27475637463546372634263) = box11104_10_gram40_run0 :=
  box11104_10_gram40_run0_eq

def box11104_10_gram40 : Tree 12 := .close 14 0xa543a3525432a3765376327575a4a674a27475637463546372634263
private theorem box11104_10_gram40_checked : box11104_10_gram40.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram40_run (by decide +kernel)

def box11104_10_gram38 : Tree 12 := .split 21 0xa2537561a341a197a376a674a25474634263516391437562653254323240743093645463706360434031 3 6 (79322170257643) box11104_10_gram39 box11104_10_gram40
private theorem box11104_10_gram38_checked : box11104_10_gram38.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box11104_10_gram38_run box11104_10_gram38_left_eq box11104_10_gram38_right_eq box11104_10_gram39_checked box11104_10_gram40_checked

def box11104_10_gram28 : Tree 12 := .split 0 0x0 3 4 (44219253598314) box11104_10_gram29 box11104_10_gram38
private theorem box11104_10_gram28_checked : box11104_10_gram28.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram28_run box11104_10_gram28_left_eq box11104_10_gram28_right_eq box11104_10_gram29_checked box11104_10_gram38_checked

private def box11104_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram27_right.bind (run row11104Orientation.signs 1 0x6031))).map Grid.toRows)
private def box11104_10_gram41_run0 : Option (Grid 12) := box11104_10_gram41_run0Rows.map Grid.ofRows
private theorem box11104_10_gram41_run0_eq : (box11104_10_gram27_right.bind (run row11104Orientation.signs 1 0x6031)) = box11104_10_gram41_run0 := by decide +kernel

private theorem box11104_10_gram41_run : box11104_10_gram27_right.bind (run row11104Orientation.signs 1 0x6031) = box11104_10_gram41_run0 :=
  box11104_10_gram41_run0_eq

private def box11104_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram41_run0 0 0 3 4 (44219253598314) false).map Grid.toRows)
private def box11104_10_gram41_left : Option (Grid 12) := box11104_10_gram41_leftRows.map Grid.ofRows
private theorem box11104_10_gram41_left_eq : splitChild? row11104Orientation.signs box11104_10_gram41_run0 0 0 3 4 (44219253598314) false = box11104_10_gram41_left := by decide +kernel

private def box11104_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram41_run0 0 0 3 4 (44219253598314) true).map Grid.toRows)
private def box11104_10_gram41_right : Option (Grid 12) := box11104_10_gram41_rightRows.map Grid.ofRows
private theorem box11104_10_gram41_right_eq : splitChild? row11104Orientation.signs box11104_10_gram41_run0 0 0 3 4 (44219253598314) true = box11104_10_gram41_right := by decide +kernel

private def box11104_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram41_left.bind (run row11104Orientation.signs 3 0x324065434031))).map Grid.toRows)
private def box11104_10_gram42_run0 : Option (Grid 12) := box11104_10_gram42_run0Rows.map Grid.ofRows
private theorem box11104_10_gram42_run0_eq : (box11104_10_gram41_left.bind (run row11104Orientation.signs 3 0x324065434031)) = box11104_10_gram42_run0 := by decide +kernel

private theorem box11104_10_gram42_run : box11104_10_gram41_left.bind (run row11104Orientation.signs 3 0x324065434031) = box11104_10_gram42_run0 :=
  box11104_10_gram42_run0_eq

private def box11104_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram42_run0 0 0 3 6 (101288750815001) false).map Grid.toRows)
private def box11104_10_gram42_left : Option (Grid 12) := box11104_10_gram42_leftRows.map Grid.ofRows
private theorem box11104_10_gram42_left_eq : splitChild? row11104Orientation.signs box11104_10_gram42_run0 0 0 3 6 (101288750815001) false = box11104_10_gram42_left := by decide +kernel

private def box11104_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram42_run0 0 0 3 6 (101288750815001) true).map Grid.toRows)
private def box11104_10_gram42_right : Option (Grid 12) := box11104_10_gram42_rightRows.map Grid.ofRows
private theorem box11104_10_gram42_right_eq : splitChild? row11104Orientation.signs box11104_10_gram42_run0 0 0 3 6 (101288750815001) true = box11104_10_gram42_right := by decide +kernel

private def box11104_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram42_left.bind (run row11104Orientation.signs 2 0x75627263))).map Grid.toRows)
private def box11104_10_gram43_run0 : Option (Grid 12) := box11104_10_gram43_run0Rows.map Grid.ofRows
private theorem box11104_10_gram43_run0_eq : (box11104_10_gram42_left.bind (run row11104Orientation.signs 2 0x75627263)) = box11104_10_gram43_run0 := by decide +kernel

private theorem box11104_10_gram43_run : box11104_10_gram42_left.bind (run row11104Orientation.signs 2 0x75627263) = box11104_10_gram43_run0 :=
  box11104_10_gram43_run0_eq

private def box11104_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram43_run0 0 0 3 4 (34312486231282) false).map Grid.toRows)
private def box11104_10_gram43_left : Option (Grid 12) := box11104_10_gram43_leftRows.map Grid.ofRows
private theorem box11104_10_gram43_left_eq : splitChild? row11104Orientation.signs box11104_10_gram43_run0 0 0 3 4 (34312486231282) false = box11104_10_gram43_left := by decide +kernel

private def box11104_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram43_run0 0 0 3 4 (34312486231282) true).map Grid.toRows)
private def box11104_10_gram43_right : Option (Grid 12) := box11104_10_gram43_rightRows.map Grid.ofRows
private theorem box11104_10_gram43_right_eq : splitChild? row11104Orientation.signs box11104_10_gram43_run0 0 0 3 4 (34312486231282) true = box11104_10_gram43_right := by decide +kernel

private def box11104_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram43_left.bind (run row11104Orientation.signs 16 0x8043903175212170b59384937263516370639143904332409364604374314031))).map Grid.toRows)
private def box11104_10_gram44_run0 : Option (Grid 12) := box11104_10_gram44_run0Rows.map Grid.ofRows
private theorem box11104_10_gram44_run0_eq : (box11104_10_gram43_left.bind (run row11104Orientation.signs 16 0x8043903175212170b59384937263516370639143904332409364604374314031)) = box11104_10_gram44_run0 := by decide +kernel

private theorem box11104_10_gram44_run : box11104_10_gram43_left.bind (run row11104Orientation.signs 16 0x8043903175212170b59384937263516370639143904332409364604374314031) = box11104_10_gram44_run0 :=
  box11104_10_gram44_run0_eq

private def box11104_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram44_run0 0 0 3 6 (95797105675661) false).map Grid.toRows)
private def box11104_10_gram44_left : Option (Grid 12) := box11104_10_gram44_leftRows.map Grid.ofRows
private theorem box11104_10_gram44_left_eq : splitChild? row11104Orientation.signs box11104_10_gram44_run0 0 0 3 6 (95797105675661) false = box11104_10_gram44_left := by decide +kernel

private def box11104_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram44_run0 0 0 3 6 (95797105675661) true).map Grid.toRows)
private def box11104_10_gram44_right : Option (Grid 12) := box11104_10_gram44_rightRows.map Grid.ofRows
private theorem box11104_10_gram44_right_eq : splitChild? row11104Orientation.signs box11104_10_gram44_run0 0 0 3 6 (95797105675661) true = box11104_10_gram44_right := by decide +kernel

private def box11104_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram44_left.bind (run row11104Orientation.signs 30 0x8450543040535043506254bab573657375b8b57387637563864380436532326075a4b493849360318790a7b9b3979764936474635463706361436043))).map Grid.toRows)
private def box11104_10_gram45_run0 : Option (Grid 12) := box11104_10_gram45_run0Rows.map Grid.ofRows
private theorem box11104_10_gram45_run0_eq : (box11104_10_gram44_left.bind (run row11104Orientation.signs 30 0x8450543040535043506254bab573657375b8b57387637563864380436532326075a4b493849360318790a7b9b3979764936474635463706361436043)) = box11104_10_gram45_run0 := by decide +kernel

private theorem box11104_10_gram45_run : box11104_10_gram44_left.bind (run row11104Orientation.signs 30 0x8450543040535043506254bab573657375b8b57387637563864380436532326075a4b493849360318790a7b9b3979764936474635463706361436043) = box11104_10_gram45_run0 :=
  box11104_10_gram45_run0_eq

def box11104_10_gram45 : Tree 12 := .close 30 0x8450543040535043506254bab573657375b8b57387637563864380436532326075a4b493849360318790a7b9b3979764936474635463706361436043
private theorem box11104_10_gram45_checked : box11104_10_gram45.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box11104_10_gram45_run (by decide +kernel)

private def box11104_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram44_right.bind (run row11104Orientation.signs 32 0x8450543053b88065b5736573756340536543536250626052657380435043603154ba75b861948793b4938493b57387638790b398b39775a497649364756374635463706386436543))).map Grid.toRows)
private def box11104_10_gram46_run0 : Option (Grid 12) := box11104_10_gram46_run0Rows.map Grid.ofRows
private theorem box11104_10_gram46_run0_eq : (box11104_10_gram44_right.bind (run row11104Orientation.signs 32 0x8450543053b88065b5736573756340536543536250626052657380435043603154ba75b861948793b4938493b57387638790b398b39775a497649364756374635463706386436543)) = box11104_10_gram46_run0 := by decide +kernel

private def box11104_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram46_run0.bind (run row11104Orientation.signs 4 0x8450543053b88065))).map Grid.toRows)
private def box11104_10_gram46_run32 : Option (Grid 12) := box11104_10_gram46_run32Rows.map Grid.ofRows
private theorem box11104_10_gram46_run32_eq : (box11104_10_gram46_run0.bind (run row11104Orientation.signs 4 0x8450543053b88065)) = box11104_10_gram46_run32 := by decide +kernel

private theorem box11104_10_gram46_run : box11104_10_gram44_right.bind (run row11104Orientation.signs 36 0x8450543053b88065b5736573756340536543536250626052657380435043603154ba75b861948793b4938493b57387638790b398b39775a497649364756374635463706386436543) = box11104_10_gram46_run32 :=
  run_from_eq row11104Orientation.signs 32 4 0x8450543053b88065b5736573756340536543536250626052657380435043603154ba75b861948793b4938493b57387638790b398b39775a497649364756374635463706386436543 box11104_10_gram46_run0_eq (box11104_10_gram46_run32_eq)

def box11104_10_gram46 : Tree 12 := .close 36 0x8450543053b88065b5736573756340536543536250626052657380435043603154ba75b861948793b4938493b57387638790b398b39775a497649364756374635463706386436543
private theorem box11104_10_gram46_checked : box11104_10_gram46.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram46_run (by decide +kernel)

def box11104_10_gram44 : Tree 12 := .split 16 0x8043903175212170b59384937263516370639143904332409364604374314031 3 6 (95797105675661) box11104_10_gram45 box11104_10_gram46
private theorem box11104_10_gram44_checked : box11104_10_gram44.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram44_run box11104_10_gram44_left_eq box11104_10_gram44_right_eq box11104_10_gram45_checked box11104_10_gram46_checked

private def box11104_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram43_right.bind (run row11104Orientation.signs 14 0x75a454a375637562653254323240a376a67474637432a34140313240))).map Grid.toRows)
private def box11104_10_gram47_run0 : Option (Grid 12) := box11104_10_gram47_run0Rows.map Grid.ofRows
private theorem box11104_10_gram47_run0_eq : (box11104_10_gram43_right.bind (run row11104Orientation.signs 14 0x75a454a375637562653254323240a376a67474637432a34140313240)) = box11104_10_gram47_run0 := by decide +kernel

private theorem box11104_10_gram47_run : box11104_10_gram43_right.bind (run row11104Orientation.signs 14 0x75a454a375637562653254323240a376a67474637432a34140313240) = box11104_10_gram47_run0 :=
  box11104_10_gram47_run0_eq

def box11104_10_gram47 : Tree 12 := .close 14 0x75a454a375637562653254323240a376a67474637432a34140313240
private theorem box11104_10_gram47_checked : box11104_10_gram47.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram47_run (by decide +kernel)

def box11104_10_gram43 : Tree 12 := .split 2 0x75627263 3 4 (34312486231282) box11104_10_gram44 box11104_10_gram47
private theorem box11104_10_gram43_checked : box11104_10_gram43.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram43_run box11104_10_gram43_left_eq box11104_10_gram43_right_eq box11104_10_gram44_checked box11104_10_gram47_checked

private def box11104_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram42_right.bind (run row11104Orientation.signs 2 0x75627263))).map Grid.toRows)
private def box11104_10_gram48_run0 : Option (Grid 12) := box11104_10_gram48_run0Rows.map Grid.ofRows
private theorem box11104_10_gram48_run0_eq : (box11104_10_gram42_right.bind (run row11104Orientation.signs 2 0x75627263)) = box11104_10_gram48_run0 := by decide +kernel

private theorem box11104_10_gram48_run : box11104_10_gram42_right.bind (run row11104Orientation.signs 2 0x75627263) = box11104_10_gram48_run0 :=
  box11104_10_gram48_run0_eq

private def box11104_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram48_run0 0 0 3 4 (34312486231282) false).map Grid.toRows)
private def box11104_10_gram48_left : Option (Grid 12) := box11104_10_gram48_leftRows.map Grid.ofRows
private theorem box11104_10_gram48_left_eq : splitChild? row11104Orientation.signs box11104_10_gram48_run0 0 0 3 4 (34312486231282) false = box11104_10_gram48_left := by decide +kernel

private def box11104_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram48_run0 0 0 3 4 (34312486231282) true).map Grid.toRows)
private def box11104_10_gram48_right : Option (Grid 12) := box11104_10_gram48_rightRows.map Grid.ofRows
private theorem box11104_10_gram48_right_eq : splitChild? row11104Orientation.signs box11104_10_gram48_run0 0 0 3 4 (34312486231282) true = box11104_10_gram48_right := by decide +kernel

private def box11104_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram48_left.bind (run row11104Orientation.signs 32 0x75a454bab57375a454bab57375a454bab57375a454bab57375a4726154ba6194b593b4939583b483b183b2737563954392439143752121703240a7b9b398b397a67497649364746351637063654381436043a34174314031))).map Grid.toRows)
private def box11104_10_gram49_run0 : Option (Grid 12) := box11104_10_gram49_run0Rows.map Grid.ofRows
private theorem box11104_10_gram49_run0_eq : (box11104_10_gram48_left.bind (run row11104Orientation.signs 32 0x75a454bab57375a454bab57375a454bab57375a454bab57375a4726154ba6194b593b4939583b483b183b2737563954392439143752121703240a7b9b398b397a67497649364746351637063654381436043a34174314031)) = box11104_10_gram49_run0 := by decide +kernel

private def box11104_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram49_run0.bind (run row11104Orientation.signs 12 0x75a454bab57375a454bab57375a454bab57375a454bab573))).map Grid.toRows)
private def box11104_10_gram49_run32 : Option (Grid 12) := box11104_10_gram49_run32Rows.map Grid.ofRows
private theorem box11104_10_gram49_run32_eq : (box11104_10_gram49_run0.bind (run row11104Orientation.signs 12 0x75a454bab57375a454bab57375a454bab57375a454bab573)) = box11104_10_gram49_run32 := by decide +kernel

private theorem box11104_10_gram49_run : box11104_10_gram48_left.bind (run row11104Orientation.signs 44 0x75a454bab57375a454bab57375a454bab57375a454bab57375a4726154ba6194b593b4939583b483b183b2737563954392439143752121703240a7b9b398b397a67497649364746351637063654381436043a34174314031) = box11104_10_gram49_run32 :=
  run_from_eq row11104Orientation.signs 32 12 0x75a454bab57375a454bab57375a454bab57375a454bab57375a4726154ba6194b593b4939583b483b183b2737563954392439143752121703240a7b9b398b397a67497649364746351637063654381436043a34174314031 box11104_10_gram49_run0_eq (box11104_10_gram49_run32_eq)

private def box11104_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram49_run32 0 0 3 6 (106780395954340) false).map Grid.toRows)
private def box11104_10_gram49_left : Option (Grid 12) := box11104_10_gram49_leftRows.map Grid.ofRows
private theorem box11104_10_gram49_left_eq : splitChild? row11104Orientation.signs box11104_10_gram49_run32 0 0 3 6 (106780395954340) false = box11104_10_gram49_left := by decide +kernel

private def box11104_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram49_run32 0 0 3 6 (106780395954340) true).map Grid.toRows)
private def box11104_10_gram49_right : Option (Grid 12) := box11104_10_gram49_rightRows.map Grid.ofRows
private theorem box11104_10_gram49_right_eq : splitChild? row11104Orientation.signs box11104_10_gram49_run32 0 0 3 6 (106780395954340) true = box11104_10_gram49_right := by decide +kernel

private def box11104_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram49_left.bind (run row11104Orientation.signs 32 0x312032b732b6b376b685b2858265b673b57365737563726386438243b362b6326532b2712170321072b953b8b1a6b2a575a46194a164a25432548493b673b5737563a643a2439143217054baa7b953b8b497b397a397b297b197a37675a4b274a76497649364b5737563746372637163706361436043))).map Grid.toRows)
private def box11104_10_gram50_run0 : Option (Grid 12) := box11104_10_gram50_run0Rows.map Grid.ofRows
private theorem box11104_10_gram50_run0_eq : (box11104_10_gram49_left.bind (run row11104Orientation.signs 32 0x312032b732b6b376b685b2858265b673b57365737563726386438243b362b6326532b2712170321072b953b8b1a6b2a575a46194a164a25432548493b673b5737563a643a2439143217054baa7b953b8b497b397a397b297b197a37675a4b274a76497649364b5737563746372637163706361436043)) = box11104_10_gram50_run0 := by decide +kernel

private def box11104_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram50_run0.bind (run row11104Orientation.signs 27 0x312032b732b6b376b685b2858265b673b57365737563726386438243b362b6326532b2712170321072b953b8b1a6b2a575a46194a164))).map Grid.toRows)
private def box11104_10_gram50_run32 : Option (Grid 12) := box11104_10_gram50_run32Rows.map Grid.ofRows
private theorem box11104_10_gram50_run32_eq : (box11104_10_gram50_run0.bind (run row11104Orientation.signs 27 0x312032b732b6b376b685b2858265b673b57365737563726386438243b362b6326532b2712170321072b953b8b1a6b2a575a46194a164)) = box11104_10_gram50_run32 := by decide +kernel

private theorem box11104_10_gram50_run : box11104_10_gram49_left.bind (run row11104Orientation.signs 59 0x312032b732b6b376b685b2858265b673b57365737563726386438243b362b6326532b2712170321072b953b8b1a6b2a575a46194a164a25432548493b673b5737563a643a2439143217054baa7b953b8b497b397a397b297b197a37675a4b274a76497649364b5737563746372637163706361436043) = box11104_10_gram50_run32 :=
  run_from_eq row11104Orientation.signs 32 27 0x312032b732b6b376b685b2858265b673b57365737563726386438243b362b6326532b2712170321072b953b8b1a6b2a575a46194a164a25432548493b673b5737563a643a2439143217054baa7b953b8b497b397a397b297b197a37675a4b274a76497649364b5737563746372637163706361436043 box11104_10_gram50_run0_eq (box11104_10_gram50_run32_eq)

def box11104_10_gram50 : Tree 12 := .close 59 0x312032b732b6b376b685b2858265b673b57365737563726386438243b362b6326532b2712170321072b953b8b1a6b2a575a46194a164a25432548493b673b5737563a643a2439143217054baa7b953b8b497b397a397b297b197a37675a4b274a76497649364b5737563746372637163706361436043
private theorem box11104_10_gram50_checked : box11104_10_gram50.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box11104_10_gram50_run (by decide +kernel)

private def box11104_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram49_right.bind (run row11104Orientation.signs 19 0x312032b732b6b2a5a254b6737263a24354bab398b497b397a397a376b2749764936432647463))).map Grid.toRows)
private def box11104_10_gram51_run0 : Option (Grid 12) := box11104_10_gram51_run0Rows.map Grid.ofRows
private theorem box11104_10_gram51_run0_eq : (box11104_10_gram49_right.bind (run row11104Orientation.signs 19 0x312032b732b6b2a5a254b6737263a24354bab398b497b397a397a376b2749764936432647463)) = box11104_10_gram51_run0 := by decide +kernel

private theorem box11104_10_gram51_run : box11104_10_gram49_right.bind (run row11104Orientation.signs 19 0x312032b732b6b2a5a254b6737263a24354bab398b497b397a397a376b2749764936432647463) = box11104_10_gram51_run0 :=
  box11104_10_gram51_run0_eq

def box11104_10_gram51 : Tree 12 := .close 19 0x312032b732b6b2a5a254b6737263a24354bab398b497b397a397a376b2749764936432647463
private theorem box11104_10_gram51_checked : box11104_10_gram51.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram51_run (by decide +kernel)

def box11104_10_gram49 : Tree 12 := .split 44 0x75a454bab57375a454bab57375a454bab57375a454bab57375a4726154ba6194b593b4939583b483b183b2737563954392439143752121703240a7b9b398b397a67497649364746351637063654381436043a34174314031 3 6 (106780395954340) box11104_10_gram50 box11104_10_gram51
private theorem box11104_10_gram49_checked : box11104_10_gram49.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram49_run box11104_10_gram49_left_eq box11104_10_gram49_right_eq box11104_10_gram50_checked box11104_10_gram51_checked

private def box11104_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram48_right.bind (run row11104Orientation.signs 18 0xa25454a34263a2435432a3413240a397a197a376a6749764936474637163614374324031))).map Grid.toRows)
private def box11104_10_gram52_run0 : Option (Grid 12) := box11104_10_gram52_run0Rows.map Grid.ofRows
private theorem box11104_10_gram52_run0_eq : (box11104_10_gram48_right.bind (run row11104Orientation.signs 18 0xa25454a34263a2435432a3413240a397a197a376a6749764936474637163614374324031)) = box11104_10_gram52_run0 := by decide +kernel

private theorem box11104_10_gram52_run : box11104_10_gram48_right.bind (run row11104Orientation.signs 18 0xa25454a34263a2435432a3413240a397a197a376a6749764936474637163614374324031) = box11104_10_gram52_run0 :=
  box11104_10_gram52_run0_eq

def box11104_10_gram52 : Tree 12 := .close 18 0xa25454a34263a2435432a3413240a397a197a376a6749764936474637163614374324031
private theorem box11104_10_gram52_checked : box11104_10_gram52.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram52_run (by decide +kernel)

def box11104_10_gram48 : Tree 12 := .split 2 0x75627263 3 4 (34312486231282) box11104_10_gram49 box11104_10_gram52
private theorem box11104_10_gram48_checked : box11104_10_gram48.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box11104_10_gram48_run box11104_10_gram48_left_eq box11104_10_gram48_right_eq box11104_10_gram49_checked box11104_10_gram52_checked

def box11104_10_gram42 : Tree 12 := .split 3 0x324065434031 3 6 (101288750815001) box11104_10_gram43 box11104_10_gram48
private theorem box11104_10_gram42_checked : box11104_10_gram42.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram41_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram42_run box11104_10_gram42_left_eq box11104_10_gram42_right_eq box11104_10_gram43_checked box11104_10_gram48_checked

private def box11104_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram41_right.bind (run row11104Orientation.signs 32 0xa25454a342a3a253a243a372a342a7325432a376537675a4a67475637263a253a643653274325432a341a34032407430a297a197a097726342637063924391439043756265326032904132409364a2545463726365434031))).map Grid.toRows)
private def box11104_10_gram53_run0 : Option (Grid 12) := box11104_10_gram53_run0Rows.map Grid.ofRows
private theorem box11104_10_gram53_run0_eq : (box11104_10_gram41_right.bind (run row11104Orientation.signs 32 0xa25454a342a3a253a243a372a342a7325432a376537675a4a67475637263a253a643653274325432a341a34032407430a297a197a097726342637063924391439043756265326032904132409364a2545463726365434031)) = box11104_10_gram53_run0 := by decide +kernel

private def box11104_10_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram53_run0.bind (run row11104Orientation.signs 12 0xa25454a342a3a253a243a372a342a7325432a376537675a4))).map Grid.toRows)
private def box11104_10_gram53_run32 : Option (Grid 12) := box11104_10_gram53_run32Rows.map Grid.ofRows
private theorem box11104_10_gram53_run32_eq : (box11104_10_gram53_run0.bind (run row11104Orientation.signs 12 0xa25454a342a3a253a243a372a342a7325432a376537675a4)) = box11104_10_gram53_run32 := by decide +kernel

private theorem box11104_10_gram53_run : box11104_10_gram41_right.bind (run row11104Orientation.signs 44 0xa25454a342a3a253a243a372a342a7325432a376537675a4a67475637263a253a643653274325432a341a34032407430a297a197a097726342637063924391439043756265326032904132409364a2545463726365434031) = box11104_10_gram53_run32 :=
  run_from_eq row11104Orientation.signs 32 12 0xa25454a342a3a253a243a372a342a7325432a376537675a4a67475637263a253a643653274325432a341a34032407430a297a197a097726342637063924391439043756265326032904132409364a2545463726365434031 box11104_10_gram53_run0_eq (box11104_10_gram53_run32_eq)

def box11104_10_gram53 : Tree 12 := .close 44 0xa25454a342a3a253a243a372a342a7325432a376537675a4a67475637263a253a643653274325432a341a34032407430a297a197a097726342637063924391439043756265326032904132409364a2545463726365434031
private theorem box11104_10_gram53_checked : box11104_10_gram53.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram53_run (by decide +kernel)

def box11104_10_gram41 : Tree 12 := .split 1 0x6031 3 4 (44219253598314) box11104_10_gram42 box11104_10_gram53
private theorem box11104_10_gram41_checked : box11104_10_gram41.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box11104_10_gram41_run box11104_10_gram41_left_eq box11104_10_gram41_right_eq box11104_10_gram42_checked box11104_10_gram53_checked

def box11104_10_gram27 : Tree 12 := .split 3 0x321021404031 3 6 (90305460536322) box11104_10_gram28 box11104_10_gram41
private theorem box11104_10_gram27_checked : box11104_10_gram27.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram27_run box11104_10_gram27_left_eq box11104_10_gram27_right_eq box11104_10_gram28_checked box11104_10_gram41_checked

private def box11104_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram26_right.bind (run row11104Orientation.signs 8 0x75627263924365323240936465434031))).map Grid.toRows)
private def box11104_10_gram54_run0 : Option (Grid 12) := box11104_10_gram54_run0Rows.map Grid.ofRows
private theorem box11104_10_gram54_run0_eq : (box11104_10_gram26_right.bind (run row11104Orientation.signs 8 0x75627263924365323240936465434031)) = box11104_10_gram54_run0 := by decide +kernel

private theorem box11104_10_gram54_run : box11104_10_gram26_right.bind (run row11104Orientation.signs 8 0x75627263924365323240936465434031) = box11104_10_gram54_run0 :=
  box11104_10_gram54_run0_eq

private def box11104_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram54_run0 0 0 3 6 (90305460536322) false).map Grid.toRows)
private def box11104_10_gram54_left : Option (Grid 12) := box11104_10_gram54_leftRows.map Grid.ofRows
private theorem box11104_10_gram54_left_eq : splitChild? row11104Orientation.signs box11104_10_gram54_run0 0 0 3 6 (90305460536322) false = box11104_10_gram54_left := by decide +kernel

private def box11104_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram54_run0 0 0 3 6 (90305460536322) true).map Grid.toRows)
private def box11104_10_gram54_right : Option (Grid 12) := box11104_10_gram54_rightRows.map Grid.ofRows
private theorem box11104_10_gram54_right_eq : splitChild? row11104Orientation.signs box11104_10_gram54_run0 0 0 3 6 (90305460536322) true = box11104_10_gram54_right := by decide +kernel

private def box11104_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram54_left.bind (run row11104Orientation.signs 8 0xa340a097906260329264a25454634263))).map Grid.toRows)
private def box11104_10_gram55_run0 : Option (Grid 12) := box11104_10_gram55_run0Rows.map Grid.ofRows
private theorem box11104_10_gram55_run0_eq : (box11104_10_gram54_left.bind (run row11104Orientation.signs 8 0xa340a097906260329264a25454634263)) = box11104_10_gram55_run0 := by decide +kernel

private theorem box11104_10_gram55_run : box11104_10_gram54_left.bind (run row11104Orientation.signs 8 0xa340a097906260329264a25454634263) = box11104_10_gram55_run0 :=
  box11104_10_gram55_run0_eq

private def box11104_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram55_run0 0 0 3 4 (83846323066442) false).map Grid.toRows)
private def box11104_10_gram55_left : Option (Grid 12) := box11104_10_gram55_leftRows.map Grid.ofRows
private theorem box11104_10_gram55_left_eq : splitChild? row11104Orientation.signs box11104_10_gram55_run0 0 0 3 4 (83846323066442) false = box11104_10_gram55_left := by decide +kernel

private def box11104_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram55_run0 0 0 3 4 (83846323066442) true).map Grid.toRows)
private def box11104_10_gram55_right : Option (Grid 12) := box11104_10_gram55_rightRows.map Grid.ofRows
private theorem box11104_10_gram55_right_eq : splitChild? row11104Orientation.signs box11104_10_gram55_run0 0 0 3 4 (83846323066442) true = box11104_10_gram55_right := by decide +kernel

private def box11104_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram55_left.bind (run row11104Orientation.signs 32 0xa352a3423240537642a575a454a3a253a243a372a342a732653254327261a341a34032407430a197a0977463726342637063a2539143214390437432a34140313240))).map Grid.toRows)
private def box11104_10_gram56_run0 : Option (Grid 12) := box11104_10_gram56_run0Rows.map Grid.ofRows
private theorem box11104_10_gram56_run0_eq : (box11104_10_gram55_left.bind (run row11104Orientation.signs 32 0xa352a3423240537642a575a454a3a253a243a372a342a732653254327261a341a34032407430a197a0977463726342637063a2539143214390437432a34140313240)) = box11104_10_gram56_run0 := by decide +kernel

private def box11104_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram56_run0.bind (run row11104Orientation.signs 1 0xa352))).map Grid.toRows)
private def box11104_10_gram56_run32 : Option (Grid 12) := box11104_10_gram56_run32Rows.map Grid.ofRows
private theorem box11104_10_gram56_run32_eq : (box11104_10_gram56_run0.bind (run row11104Orientation.signs 1 0xa352)) = box11104_10_gram56_run32 := by decide +kernel

private theorem box11104_10_gram56_run : box11104_10_gram55_left.bind (run row11104Orientation.signs 33 0xa352a3423240537642a575a454a3a253a243a372a342a732653254327261a341a34032407430a197a0977463726342637063a2539143214390437432a34140313240) = box11104_10_gram56_run32 :=
  run_from_eq row11104Orientation.signs 32 1 0xa352a3423240537642a575a454a3a253a243a372a342a732653254327261a341a34032407430a197a0977463726342637063a2539143214390437432a34140313240 box11104_10_gram56_run0_eq (box11104_10_gram56_run32_eq)

def box11104_10_gram56 : Tree 12 := .close 33 0xa352a3423240537642a575a454a3a253a243a372a342a732653254327261a341a34032407430a197a0977463726342637063a2539143214390437432a34140313240
private theorem box11104_10_gram56_checked : box11104_10_gram56.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box11104_10_gram56_run (by decide +kernel)

private def box11104_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram55_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_10_gram57_run0 : Option (Grid 12) := box11104_10_gram57_run0Rows.map Grid.ofRows
private theorem box11104_10_gram57_run0_eq : (box11104_10_gram55_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_10_gram57_run0 := by decide +kernel

private theorem box11104_10_gram57_run : box11104_10_gram55_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_10_gram57_run0 :=
  box11104_10_gram57_run0_eq

def box11104_10_gram57 : Tree 12 := .close 3 0x432032644031
private theorem box11104_10_gram57_checked : box11104_10_gram57.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram57_run (by decide +kernel)

def box11104_10_gram55 : Tree 12 := .split 8 0xa340a097906260329264a25454634263 3 4 (83846323066442) box11104_10_gram56 box11104_10_gram57
private theorem box11104_10_gram55_checked : box11104_10_gram55.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram55_run box11104_10_gram55_left_eq box11104_10_gram55_right_eq box11104_10_gram56_checked box11104_10_gram57_checked

private def box11104_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram54_right.bind (run row11104Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11104_10_gram58_run0 : Option (Grid 12) := box11104_10_gram58_run0Rows.map Grid.ofRows
private theorem box11104_10_gram58_run0_eq : (box11104_10_gram54_right.bind (run row11104Orientation.signs 4 0x3120326421434362)) = box11104_10_gram58_run0 := by decide +kernel

private theorem box11104_10_gram58_run : box11104_10_gram54_right.bind (run row11104Orientation.signs 4 0x3120326421434362) = box11104_10_gram58_run0 :=
  box11104_10_gram58_run0_eq

def box11104_10_gram58 : Tree 12 := .close 4 0x3120326421434362
private theorem box11104_10_gram58_checked : box11104_10_gram58.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram58_run (by decide +kernel)

def box11104_10_gram54 : Tree 12 := .split 8 0x75627263924365323240936465434031 3 6 (90305460536322) box11104_10_gram55 box11104_10_gram58
private theorem box11104_10_gram54_checked : box11104_10_gram54.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box11104_10_gram54_run box11104_10_gram54_left_eq box11104_10_gram54_right_eq box11104_10_gram55_checked box11104_10_gram58_checked

def box11104_10_gram26 : Tree 12 := .split 0 0x0 3 4 (64032788332378) box11104_10_gram27 box11104_10_gram54
theorem box11104_10_gram26_checked : box11104_10_gram26.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box11104_10_gram26_run box11104_10_gram26_left_eq box11104_10_gram26_right_eq box11104_10_gram27_checked box11104_10_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
