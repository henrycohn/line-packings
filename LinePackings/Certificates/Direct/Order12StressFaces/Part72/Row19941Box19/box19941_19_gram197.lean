module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

/-! # Gram checks for row 19941 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_19_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram196_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_19_gram197_run0 : Option (Grid 12) := box19941_19_gram197_run0Rows.map Grid.ofRows
private theorem box19941_19_gram197_run0_eq : (box19941_19_gram196_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_19_gram197_run0 := by decide +kernel

private theorem box19941_19_gram197_run : box19941_19_gram196_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_19_gram197_run0 :=
  box19941_19_gram197_run0_eq

private def box19941_19_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram197_run0 0 0 3 11 (-92719166090921) false).map Grid.toRows)
private def box19941_19_gram197_left : Option (Grid 12) := box19941_19_gram197_leftRows.map Grid.ofRows
private theorem box19941_19_gram197_left_eq : splitChild? row19941Orientation.signs box19941_19_gram197_run0 0 0 3 11 (-92719166090921) false = box19941_19_gram197_left := by decide +kernel

private def box19941_19_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram197_run0 0 0 3 11 (-92719166090921) true).map Grid.toRows)
private def box19941_19_gram197_right : Option (Grid 12) := box19941_19_gram197_rightRows.map Grid.ofRows
private theorem box19941_19_gram197_right_eq : splitChild? row19941Orientation.signs box19941_19_gram197_run0 0 0 3 11 (-92719166090921) true = box19941_19_gram197_right := by decide +kernel

private theorem box19941_19_gram198_run : box19941_19_gram197_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram197_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram197_left

private def box19941_19_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram197_left 0 0 4 11 (46813935644152) false).map Grid.toRows)
private def box19941_19_gram198_left : Option (Grid 12) := box19941_19_gram198_leftRows.map Grid.ofRows
private theorem box19941_19_gram198_left_eq : splitChild? row19941Orientation.signs box19941_19_gram197_left 0 0 4 11 (46813935644152) false = box19941_19_gram198_left := by decide +kernel

private def box19941_19_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram197_left 0 0 4 11 (46813935644152) true).map Grid.toRows)
private def box19941_19_gram198_right : Option (Grid 12) := box19941_19_gram198_rightRows.map Grid.ofRows
private theorem box19941_19_gram198_right_eq : splitChild? row19941Orientation.signs box19941_19_gram197_left 0 0 4 11 (46813935644152) true = box19941_19_gram198_right := by decide +kernel

private def box19941_19_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram198_left.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_19_gram199_run0 : Option (Grid 12) := box19941_19_gram199_run0Rows.map Grid.ofRows
private theorem box19941_19_gram199_run0_eq : (box19941_19_gram198_left.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_19_gram199_run0 := by decide +kernel

private theorem box19941_19_gram199_run : box19941_19_gram198_left.bind (run row19941Orientation.signs 1 0x43ba) = box19941_19_gram199_run0 :=
  box19941_19_gram199_run0_eq

private def box19941_19_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram199_run0 0 0 1 11 (81242858479228) false).map Grid.toRows)
private def box19941_19_gram199_left : Option (Grid 12) := box19941_19_gram199_leftRows.map Grid.ofRows
private theorem box19941_19_gram199_left_eq : splitChild? row19941Orientation.signs box19941_19_gram199_run0 0 0 1 11 (81242858479228) false = box19941_19_gram199_left := by decide +kernel

private def box19941_19_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram199_run0 0 0 1 11 (81242858479228) true).map Grid.toRows)
private def box19941_19_gram199_right : Option (Grid 12) := box19941_19_gram199_rightRows.map Grid.ofRows
private theorem box19941_19_gram199_right_eq : splitChild? row19941Orientation.signs box19941_19_gram199_run0 0 0 1 11 (81242858479228) true = box19941_19_gram199_right := by decide +kernel

private def box19941_19_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram199_left.bind (run row19941Orientation.signs 32 0x65306510631061b460b4b654b652615260526532b67164b061b0b6a0b4a02150b730a6306320b310b2103210a0b3b7a32153a04360526532a0b170b150b140b1a34153415431b03143b06520a1b450b454b3b043b65254b143b1b251b051))).map Grid.toRows)
private def box19941_19_gram200_run0 : Option (Grid 12) := box19941_19_gram200_run0Rows.map Grid.ofRows
private theorem box19941_19_gram200_run0_eq : (box19941_19_gram199_left.bind (run row19941Orientation.signs 32 0x65306510631061b460b4b654b652615260526532b67164b061b0b6a0b4a02150b730a6306320b310b2103210a0b3b7a32153a04360526532a0b170b150b140b1a34153415431b03143b06520a1b450b454b3b043b65254b143b1b251b051)) = box19941_19_gram200_run0 := by decide +kernel

private def box19941_19_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram200_run0.bind (run row19941Orientation.signs 15 0x65306510631061b460b4b654b652615260526532b67164b061b0b6a0b4a0))).map Grid.toRows)
private def box19941_19_gram200_run32 : Option (Grid 12) := box19941_19_gram200_run32Rows.map Grid.ofRows
private theorem box19941_19_gram200_run32_eq : (box19941_19_gram200_run0.bind (run row19941Orientation.signs 15 0x65306510631061b460b4b654b652615260526532b67164b061b0b6a0b4a0)) = box19941_19_gram200_run32 := by decide +kernel

private theorem box19941_19_gram200_run : box19941_19_gram199_left.bind (run row19941Orientation.signs 47 0x65306510631061b460b4b654b652615260526532b67164b061b0b6a0b4a02150b730a6306320b310b2103210a0b3b7a32153a04360526532a0b170b150b140b1a34153415431b03143b06520a1b450b454b3b043b65254b143b1b251b051) = box19941_19_gram200_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x65306510631061b460b4b654b652615260526532b67164b061b0b6a0b4a02150b730a6306320b310b2103210a0b3b7a32153a04360526532a0b170b150b140b1a34153415431b03143b06520a1b450b454b3b043b65254b143b1b251b051 box19941_19_gram200_run0_eq (box19941_19_gram200_run32_eq)

def box19941_19_gram200 : Tree 12 := .close 47 0x65306510631061b460b4b654b652615260526532b67164b061b0b6a0b4a02150b730a6306320b310b2103210a0b3b7a32153a04360526532a0b170b150b140b1a34153415431b03143b06520a1b450b454b3b043b65254b143b1b251b051
private theorem box19941_19_gram200_checked : box19941_19_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram199_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram200_run (by decide +kernel)

private def box19941_19_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram199_right.bind (run row19941Orientation.signs 17 0x70b4a04365327430632070b4b7a36052a341b0415041743140314351a1b454b1b051))).map Grid.toRows)
private def box19941_19_gram201_run0 : Option (Grid 12) := box19941_19_gram201_run0Rows.map Grid.ofRows
private theorem box19941_19_gram201_run0_eq : (box19941_19_gram199_right.bind (run row19941Orientation.signs 17 0x70b4a04365327430632070b4b7a36052a341b0415041743140314351a1b454b1b051)) = box19941_19_gram201_run0 := by decide +kernel

private theorem box19941_19_gram201_run : box19941_19_gram199_right.bind (run row19941Orientation.signs 17 0x70b4a04365327430632070b4b7a36052a341b0415041743140314351a1b454b1b051) = box19941_19_gram201_run0 :=
  box19941_19_gram201_run0_eq

private def box19941_19_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram201_run0 0 0 3 11 (-104195473702613) false).map Grid.toRows)
private def box19941_19_gram201_left : Option (Grid 12) := box19941_19_gram201_leftRows.map Grid.ofRows
private theorem box19941_19_gram201_left_eq : splitChild? row19941Orientation.signs box19941_19_gram201_run0 0 0 3 11 (-104195473702613) false = box19941_19_gram201_left := by decide +kernel

private def box19941_19_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram201_run0 0 0 3 11 (-104195473702613) true).map Grid.toRows)
private def box19941_19_gram201_right : Option (Grid 12) := box19941_19_gram201_rightRows.map Grid.ofRows
private theorem box19941_19_gram201_right_eq : splitChild? row19941Orientation.signs box19941_19_gram201_run0 0 0 3 11 (-104195473702613) true = box19941_19_gram201_right := by decide +kernel

private def box19941_19_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram201_left.bind (run row19941Orientation.signs 32 0x536232a053b6a2b5b265a0b3b6a3b2a3a563a263a063b653a6536532b05163b0b630b054506260b464b0b680869480a3a05184b064b0b6a780a36052a5b150b1a051b730a6306320a1b5a0b4a5b3a0b3b0736052a5b1a0b150b1a8b3a1b370b3b7a3b073))).map Grid.toRows)
private def box19941_19_gram202_run0 : Option (Grid 12) := box19941_19_gram202_run0Rows.map Grid.ofRows
private theorem box19941_19_gram202_run0_eq : (box19941_19_gram201_left.bind (run row19941Orientation.signs 32 0x536232a053b6a2b5b265a0b3b6a3b2a3a563a263a063b653a6536532b05163b0b630b054506260b464b0b680869480a3a05184b064b0b6a780a36052a5b150b1a051b730a6306320a1b5a0b4a5b3a0b3b0736052a5b1a0b150b1a8b3a1b370b3b7a3b073)) = box19941_19_gram202_run0 := by decide +kernel

private def box19941_19_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram202_run0.bind (run row19941Orientation.signs 18 0x536232a053b6a2b5b265a0b3b6a3b2a3a563a263a063b653a6536532b05163b0b630b054))).map Grid.toRows)
private def box19941_19_gram202_run32 : Option (Grid 12) := box19941_19_gram202_run32Rows.map Grid.ofRows
private theorem box19941_19_gram202_run32_eq : (box19941_19_gram202_run0.bind (run row19941Orientation.signs 18 0x536232a053b6a2b5b265a0b3b6a3b2a3a563a263a063b653a6536532b05163b0b630b054)) = box19941_19_gram202_run32 := by decide +kernel

private theorem box19941_19_gram202_run : box19941_19_gram201_left.bind (run row19941Orientation.signs 50 0x536232a053b6a2b5b265a0b3b6a3b2a3a563a263a063b653a6536532b05163b0b630b054506260b464b0b680869480a3a05184b064b0b6a780a36052a5b150b1a051b730a6306320a1b5a0b4a5b3a0b3b0736052a5b1a0b150b1a8b3a1b370b3b7a3b073) = box19941_19_gram202_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x536232a053b6a2b5b265a0b3b6a3b2a3a563a263a063b653a6536532b05163b0b630b054506260b464b0b680869480a3a05184b064b0b6a780a36052a5b150b1a051b730a6306320a1b5a0b4a5b3a0b3b0736052a5b1a0b150b1a8b3a1b370b3b7a3b073 box19941_19_gram202_run0_eq (box19941_19_gram202_run32_eq)

def box19941_19_gram202 : Tree 12 := .close 50 0x536232a053b6a2b5b265a0b3b6a3b2a3a563a263a063b653a6536532b05163b0b630b054506260b464b0b680869480a3a05184b064b0b6a780a36052a5b150b1a051b730a6306320a1b5a0b4a5b3a0b3b0736052a5b1a0b150b1a8b3a1b370b3b7a3b073
private theorem box19941_19_gram202_checked : box19941_19_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram201_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram202_run (by decide +kernel)

private def box19941_19_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram201_right.bind (run row19941Orientation.signs 3 0xb45353b143b1))).map Grid.toRows)
private def box19941_19_gram203_run0 : Option (Grid 12) := box19941_19_gram203_run0Rows.map Grid.ofRows
private theorem box19941_19_gram203_run0_eq : (box19941_19_gram201_right.bind (run row19941Orientation.signs 3 0xb45353b143b1)) = box19941_19_gram203_run0 := by decide +kernel

private theorem box19941_19_gram203_run : box19941_19_gram201_right.bind (run row19941Orientation.signs 3 0xb45353b143b1) = box19941_19_gram203_run0 :=
  box19941_19_gram203_run0_eq

def box19941_19_gram203 : Tree 12 := .close 3 0xb45353b143b1
private theorem box19941_19_gram203_checked : box19941_19_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram201_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram203_run (by decide +kernel)

def box19941_19_gram201 : Tree 12 := .split 17 0x70b4a04365327430632070b4b7a36052a341b0415041743140314351a1b454b1b051 3 11 (-104195473702613) box19941_19_gram202 box19941_19_gram203
private theorem box19941_19_gram201_checked : box19941_19_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram199_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram201_run box19941_19_gram201_left_eq box19941_19_gram201_right_eq box19941_19_gram202_checked box19941_19_gram203_checked

def box19941_19_gram199 : Tree 12 := .split 1 0x43ba 1 11 (81242858479228) box19941_19_gram200 box19941_19_gram201
private theorem box19941_19_gram199_checked : box19941_19_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram198_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram199_run box19941_19_gram199_left_eq box19941_19_gram199_right_eq box19941_19_gram200_checked box19941_19_gram201_checked

private theorem box19941_19_gram204_run : box19941_19_gram198_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram198_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram198_right

private def box19941_19_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram198_right 0 0 1 11 (81242858479228) false).map Grid.toRows)
private def box19941_19_gram204_left : Option (Grid 12) := box19941_19_gram204_leftRows.map Grid.ofRows
private theorem box19941_19_gram204_left_eq : splitChild? row19941Orientation.signs box19941_19_gram198_right 0 0 1 11 (81242858479228) false = box19941_19_gram204_left := by decide +kernel

private def box19941_19_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram198_right 0 0 1 11 (81242858479228) true).map Grid.toRows)
private def box19941_19_gram204_right : Option (Grid 12) := box19941_19_gram204_rightRows.map Grid.ofRows
private theorem box19941_19_gram204_right_eq : splitChild? row19941Orientation.signs box19941_19_gram198_right 0 0 1 11 (81242858479228) true = box19941_19_gram204_right := by decide +kernel

private def box19941_19_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram204_left.bind (run row19941Orientation.signs 15 0x75bab7547051b341743075ba43baa5b14351a1b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_19_gram205_run0 : Option (Grid 12) := box19941_19_gram205_run0Rows.map Grid.ofRows
private theorem box19941_19_gram205_run0_eq : (box19941_19_gram204_left.bind (run row19941Orientation.signs 15 0x75bab7547051b341743075ba43baa5b14351a1b4b65254b1b251b051b731)) = box19941_19_gram205_run0 := by decide +kernel

private theorem box19941_19_gram205_run : box19941_19_gram204_left.bind (run row19941Orientation.signs 15 0x75bab7547051b341743075ba43baa5b14351a1b4b65254b1b251b051b731) = box19941_19_gram205_run0 :=
  box19941_19_gram205_run0_eq

private def box19941_19_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram205_run0 0 0 4 11 (58290243255844) false).map Grid.toRows)
private def box19941_19_gram205_left : Option (Grid 12) := box19941_19_gram205_leftRows.map Grid.ofRows
private theorem box19941_19_gram205_left_eq : splitChild? row19941Orientation.signs box19941_19_gram205_run0 0 0 4 11 (58290243255844) false = box19941_19_gram205_left := by decide +kernel

private def box19941_19_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram205_run0 0 0 4 11 (58290243255844) true).map Grid.toRows)
private def box19941_19_gram205_right : Option (Grid 12) := box19941_19_gram205_rightRows.map Grid.ofRows
private theorem box19941_19_gram205_right_eq : splitChild? row19941Orientation.signs box19941_19_gram205_run0 0 0 4 11 (58290243255844) true = box19941_19_gram205_right := by decide +kernel

private def box19941_19_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram205_left.bind (run row19941Orientation.signs 32 0x65406530642063204296928560b49584b05485b354b382b3b253425395438543b6526052653253b143b1b671b2519541b34184b064b043b032502150b73063206120b310531093b880b3605250b140b1b671b341b031b07343517051b34175baa5b4b75454b1))).map Grid.toRows)
private def box19941_19_gram206_run0 : Option (Grid 12) := box19941_19_gram206_run0Rows.map Grid.ofRows
private theorem box19941_19_gram206_run0_eq : (box19941_19_gram205_left.bind (run row19941Orientation.signs 32 0x65406530642063204296928560b49584b05485b354b382b3b253425395438543b6526052653253b143b1b671b2519541b34184b064b043b032502150b73063206120b310531093b880b3605250b140b1b671b341b031b07343517051b34175baa5b4b75454b1)) = box19941_19_gram206_run0 := by decide +kernel

private def box19941_19_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram206_run0.bind (run row19941Orientation.signs 19 0x65406530642063204296928560b49584b05485b354b382b3b253425395438543b65260526532))).map Grid.toRows)
private def box19941_19_gram206_run32 : Option (Grid 12) := box19941_19_gram206_run32Rows.map Grid.ofRows
private theorem box19941_19_gram206_run32_eq : (box19941_19_gram206_run0.bind (run row19941Orientation.signs 19 0x65406530642063204296928560b49584b05485b354b382b3b253425395438543b65260526532)) = box19941_19_gram206_run32 := by decide +kernel

private theorem box19941_19_gram206_run : box19941_19_gram205_left.bind (run row19941Orientation.signs 51 0x65406530642063204296928560b49584b05485b354b382b3b253425395438543b6526052653253b143b1b671b2519541b34184b064b043b032502150b73063206120b310531093b880b3605250b140b1b671b341b031b07343517051b34175baa5b4b75454b1) = box19941_19_gram206_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x65406530642063204296928560b49584b05485b354b382b3b253425395438543b6526052653253b143b1b671b2519541b34184b064b043b032502150b73063206120b310531093b880b3605250b140b1b671b341b031b07343517051b34175baa5b4b75454b1 box19941_19_gram206_run0_eq (box19941_19_gram206_run32_eq)

def box19941_19_gram206 : Tree 12 := .close 51 0x65406530642063204296928560b49584b05485b354b382b3b253425395438543b6526052653253b143b1b671b2519541b34184b064b043b032502150b73063206120b310531093b880b3605250b140b1b671b341b031b07343517051b34175baa5b4b75454b1
private theorem box19941_19_gram206_checked : box19941_19_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram205_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram206_run (by decide +kernel)

private def box19941_19_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram205_right.bind (run row19941Orientation.signs 32 0xb064b6546052653264b1b6a1b67161b0b6706370b730a6306320b3106175a0b460b4605250b140b1b671a051b0317031b73071bab754b07365326571705175ba74ba71baa3b5a5b4a3b4a1b4b75474b154b17430))).map Grid.toRows)
private def box19941_19_gram207_run0 : Option (Grid 12) := box19941_19_gram207_run0Rows.map Grid.ofRows
private theorem box19941_19_gram207_run0_eq : (box19941_19_gram205_right.bind (run row19941Orientation.signs 32 0xb064b6546052653264b1b6a1b67161b0b6706370b730a6306320b3106175a0b460b4605250b140b1b671a051b0317031b73071bab754b07365326571705175ba74ba71baa3b5a5b4a3b4a1b4b75474b154b17430)) = box19941_19_gram207_run0 := by decide +kernel

private def box19941_19_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram207_run0.bind (run row19941Orientation.signs 10 0xb064b6546052653264b1b6a1b67161b0b6706370))).map Grid.toRows)
private def box19941_19_gram207_run32 : Option (Grid 12) := box19941_19_gram207_run32Rows.map Grid.ofRows
private theorem box19941_19_gram207_run32_eq : (box19941_19_gram207_run0.bind (run row19941Orientation.signs 10 0xb064b6546052653264b1b6a1b67161b0b6706370)) = box19941_19_gram207_run32 := by decide +kernel

private theorem box19941_19_gram207_run : box19941_19_gram205_right.bind (run row19941Orientation.signs 42 0xb064b6546052653264b1b6a1b67161b0b6706370b730a6306320b3106175a0b460b4605250b140b1b671a051b0317031b73071bab754b07365326571705175ba74ba71baa3b5a5b4a3b4a1b4b75474b154b17430) = box19941_19_gram207_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0xb064b6546052653264b1b6a1b67161b0b6706370b730a6306320b3106175a0b460b4605250b140b1b671a051b0317031b73071bab754b07365326571705175ba74ba71baa3b5a5b4a3b4a1b4b75474b154b17430 box19941_19_gram207_run0_eq (box19941_19_gram207_run32_eq)

def box19941_19_gram207 : Tree 12 := .close 42 0xb064b6546052653264b1b6a1b67161b0b6706370b730a6306320b3106175a0b460b4605250b140b1b671a051b0317031b73071bab754b07365326571705175ba74ba71baa3b5a5b4a3b4a1b4b75474b154b17430
private theorem box19941_19_gram207_checked : box19941_19_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram205_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram207_run (by decide +kernel)

def box19941_19_gram205 : Tree 12 := .split 15 0x75bab7547051b341743075ba43baa5b14351a1b4b65254b1b251b051b731 4 11 (58290243255844) box19941_19_gram206 box19941_19_gram207
private theorem box19941_19_gram205_checked : box19941_19_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram204_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram205_run box19941_19_gram205_left_eq box19941_19_gram205_right_eq box19941_19_gram206_checked box19941_19_gram207_checked

private def box19941_19_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram204_right.bind (run row19941Orientation.signs 6 0xa3414351a5b4a1b454b1b051))).map Grid.toRows)
private def box19941_19_gram208_run0 : Option (Grid 12) := box19941_19_gram208_run0Rows.map Grid.ofRows
private theorem box19941_19_gram208_run0_eq : (box19941_19_gram204_right.bind (run row19941Orientation.signs 6 0xa3414351a5b4a1b454b1b051)) = box19941_19_gram208_run0 := by decide +kernel

private theorem box19941_19_gram208_run : box19941_19_gram204_right.bind (run row19941Orientation.signs 6 0xa3414351a5b4a1b454b1b051) = box19941_19_gram208_run0 :=
  box19941_19_gram208_run0_eq

private def box19941_19_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram208_run0 0 0 3 11 (-104195473702613) false).map Grid.toRows)
private def box19941_19_gram208_left : Option (Grid 12) := box19941_19_gram208_leftRows.map Grid.ofRows
private theorem box19941_19_gram208_left_eq : splitChild? row19941Orientation.signs box19941_19_gram208_run0 0 0 3 11 (-104195473702613) false = box19941_19_gram208_left := by decide +kernel

private def box19941_19_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram208_run0 0 0 3 11 (-104195473702613) true).map Grid.toRows)
private def box19941_19_gram208_right : Option (Grid 12) := box19941_19_gram208_rightRows.map Grid.ofRows
private theorem box19941_19_gram208_right_eq : splitChild? row19941Orientation.signs box19941_19_gram208_run0 0 0 3 11 (-104195473702613) true = box19941_19_gram208_right := by decide +kernel

private def box19941_19_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram208_left.bind (run row19941Orientation.signs 23 0xb671b6a7a653615265326320807360526532632087b3605250b140b1b730b07370b3b073708187b3a5b381b3b731))).map Grid.toRows)
private def box19941_19_gram209_run0 : Option (Grid 12) := box19941_19_gram209_run0Rows.map Grid.ofRows
private theorem box19941_19_gram209_run0_eq : (box19941_19_gram208_left.bind (run row19941Orientation.signs 23 0xb671b6a7a653615265326320807360526532632087b3605250b140b1b730b07370b3b073708187b3a5b381b3b731)) = box19941_19_gram209_run0 := by decide +kernel

private theorem box19941_19_gram209_run : box19941_19_gram208_left.bind (run row19941Orientation.signs 23 0xb671b6a7a653615265326320807360526532632087b3605250b140b1b730b07370b3b073708187b3a5b381b3b731) = box19941_19_gram209_run0 :=
  box19941_19_gram209_run0_eq

private def box19941_19_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram209_run0 0 0 4 11 (58290243255844) false).map Grid.toRows)
private def box19941_19_gram209_left : Option (Grid 12) := box19941_19_gram209_leftRows.map Grid.ofRows
private theorem box19941_19_gram209_left_eq : splitChild? row19941Orientation.signs box19941_19_gram209_run0 0 0 4 11 (58290243255844) false = box19941_19_gram209_left := by decide +kernel

private def box19941_19_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram209_run0 0 0 4 11 (58290243255844) true).map Grid.toRows)
private def box19941_19_gram209_right : Option (Grid 12) := box19941_19_gram209_rightRows.map Grid.ofRows
private theorem box19941_19_gram209_right_eq : splitChild? row19941Orientation.signs box19941_19_gram209_run0 0 0 4 11 (58290243255844) true = box19941_19_gram209_right := by decide +kernel

private def box19941_19_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram209_left.bind (run row19941Orientation.signs 32 0x6052653265b150b1b6a1b651603163b0613061ba60b4b654b6a3b0636532a6b1b05164b063b061b0b630b054506260b4b65464b0b680b6a78694a341403184b064b0a630b6a760b4a6534351a051a3414031b68043baa1b4869454b184b064b0))).map Grid.toRows)
private def box19941_19_gram210_run0 : Option (Grid 12) := box19941_19_gram210_run0Rows.map Grid.ofRows
private theorem box19941_19_gram210_run0_eq : (box19941_19_gram209_left.bind (run row19941Orientation.signs 32 0x6052653265b150b1b6a1b651603163b0613061ba60b4b654b6a3b0636532a6b1b05164b063b061b0b630b054506260b4b65464b0b680b6a78694a341403184b064b0a630b6a760b4a6534351a051a3414031b68043baa1b4869454b184b064b0)) = box19941_19_gram210_run0 := by decide +kernel

private def box19941_19_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram210_run0.bind (run row19941Orientation.signs 16 0x6052653265b150b1b6a1b651603163b0613061ba60b4b654b6a3b0636532a6b1))).map Grid.toRows)
private def box19941_19_gram210_run32 : Option (Grid 12) := box19941_19_gram210_run32Rows.map Grid.ofRows
private theorem box19941_19_gram210_run32_eq : (box19941_19_gram210_run0.bind (run row19941Orientation.signs 16 0x6052653265b150b1b6a1b651603163b0613061ba60b4b654b6a3b0636532a6b1)) = box19941_19_gram210_run32 := by decide +kernel

private theorem box19941_19_gram210_run : box19941_19_gram209_left.bind (run row19941Orientation.signs 48 0x6052653265b150b1b6a1b651603163b0613061ba60b4b654b6a3b0636532a6b1b05164b063b061b0b630b054506260b4b65464b0b680b6a78694a341403184b064b0a630b6a760b4a6534351a051a3414031b68043baa1b4869454b184b064b0) = box19941_19_gram210_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x6052653265b150b1b6a1b651603163b0613061ba60b4b654b6a3b0636532a6b1b05164b063b061b0b630b054506260b4b65464b0b680b6a78694a341403184b064b0a630b6a760b4a6534351a051a3414031b68043baa1b4869454b184b064b0 box19941_19_gram210_run0_eq (box19941_19_gram210_run32_eq)

def box19941_19_gram210 : Tree 12 := .close 48 0x6052653265b150b1b6a1b651603163b0613061ba60b4b654b6a3b0636532a6b1b05164b063b061b0b630b054506260b4b65464b0b680b6a78694a341403184b064b0a630b6a760b4a6534351a051a3414031b68043baa1b4869454b184b064b0
private theorem box19941_19_gram210_checked : box19941_19_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram209_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram210_run (by decide +kernel)

private def box19941_19_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram209_right.bind (run row19941Orientation.signs 32 0x631061ba60b4b654b05450626152653264b1b6a163b061b0b63061b460b4b6546532b68063758694653264b0b680b6a763758694b754a65375b1a34184b064b075ba74ba71baa5b4a1b454b140b1))).map Grid.toRows)
private def box19941_19_gram211_run0 : Option (Grid 12) := box19941_19_gram211_run0Rows.map Grid.ofRows
private theorem box19941_19_gram211_run0_eq : (box19941_19_gram209_right.bind (run row19941Orientation.signs 32 0x631061ba60b4b654b05450626152653264b1b6a163b061b0b63061b460b4b6546532b68063758694653264b0b680b6a763758694b754a65375b1a34184b064b075ba74ba71baa5b4a1b454b140b1)) = box19941_19_gram211_run0 := by decide +kernel

private def box19941_19_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram211_run0.bind (run row19941Orientation.signs 7 0x631061ba60b4b654b05450626152))).map Grid.toRows)
private def box19941_19_gram211_run32 : Option (Grid 12) := box19941_19_gram211_run32Rows.map Grid.ofRows
private theorem box19941_19_gram211_run32_eq : (box19941_19_gram211_run0.bind (run row19941Orientation.signs 7 0x631061ba60b4b654b05450626152)) = box19941_19_gram211_run32 := by decide +kernel

private theorem box19941_19_gram211_run : box19941_19_gram209_right.bind (run row19941Orientation.signs 39 0x631061ba60b4b654b05450626152653264b1b6a163b061b0b63061b460b4b6546532b68063758694653264b0b680b6a763758694b754a65375b1a34184b064b075ba74ba71baa5b4a1b454b140b1) = box19941_19_gram211_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x631061ba60b4b654b05450626152653264b1b6a163b061b0b63061b460b4b6546532b68063758694653264b0b680b6a763758694b754a65375b1a34184b064b075ba74ba71baa5b4a1b454b140b1 box19941_19_gram211_run0_eq (box19941_19_gram211_run32_eq)

def box19941_19_gram211 : Tree 12 := .close 39 0x631061ba60b4b654b05450626152653264b1b6a163b061b0b63061b460b4b6546532b68063758694653264b0b680b6a763758694b754a65375b1a34184b064b075ba74ba71baa5b4a1b454b140b1
private theorem box19941_19_gram211_checked : box19941_19_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram209_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram211_run (by decide +kernel)

def box19941_19_gram209 : Tree 12 := .split 23 0xb671b6a7a653615265326320807360526532632087b3605250b140b1b730b07370b3b073708187b3a5b381b3b731 4 11 (58290243255844) box19941_19_gram210 box19941_19_gram211
private theorem box19941_19_gram209_checked : box19941_19_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram208_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram209_run box19941_19_gram209_left_eq box19941_19_gram209_right_eq box19941_19_gram210_checked box19941_19_gram211_checked

private def box19941_19_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram208_right.bind (run row19941Orientation.signs 7 0xb251b2312130321021b5b25353b1))).map Grid.toRows)
private def box19941_19_gram212_run0 : Option (Grid 12) := box19941_19_gram212_run0Rows.map Grid.ofRows
private theorem box19941_19_gram212_run0_eq : (box19941_19_gram208_right.bind (run row19941Orientation.signs 7 0xb251b2312130321021b5b25353b1)) = box19941_19_gram212_run0 := by decide +kernel

private theorem box19941_19_gram212_run : box19941_19_gram208_right.bind (run row19941Orientation.signs 7 0xb251b2312130321021b5b25353b1) = box19941_19_gram212_run0 :=
  box19941_19_gram212_run0_eq

def box19941_19_gram212 : Tree 12 := .close 7 0xb251b2312130321021b5b25353b1
private theorem box19941_19_gram212_checked : box19941_19_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram208_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram212_run (by decide +kernel)

def box19941_19_gram208 : Tree 12 := .split 6 0xa3414351a5b4a1b454b1b051 3 11 (-104195473702613) box19941_19_gram209 box19941_19_gram212
private theorem box19941_19_gram208_checked : box19941_19_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram204_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram208_run box19941_19_gram208_left_eq box19941_19_gram208_right_eq box19941_19_gram209_checked box19941_19_gram212_checked

def box19941_19_gram204 : Tree 12 := .split 0 0x0 1 11 (81242858479228) box19941_19_gram205 box19941_19_gram208
private theorem box19941_19_gram204_checked : box19941_19_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram198_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram204_run box19941_19_gram204_left_eq box19941_19_gram204_right_eq box19941_19_gram205_checked box19941_19_gram208_checked

def box19941_19_gram198 : Tree 12 := .split 0 0x0 4 11 (46813935644152) box19941_19_gram199 box19941_19_gram204
private theorem box19941_19_gram198_checked : box19941_19_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram197_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram198_run box19941_19_gram198_left_eq box19941_19_gram198_right_eq box19941_19_gram199_checked box19941_19_gram204_checked

private def box19941_19_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram197_right.bind (run row19941Orientation.signs 5 0x21b3b253215353b1b231))).map Grid.toRows)
private def box19941_19_gram213_run0 : Option (Grid 12) := box19941_19_gram213_run0Rows.map Grid.ofRows
private theorem box19941_19_gram213_run0_eq : (box19941_19_gram197_right.bind (run row19941Orientation.signs 5 0x21b3b253215353b1b231)) = box19941_19_gram213_run0 := by decide +kernel

private theorem box19941_19_gram213_run : box19941_19_gram197_right.bind (run row19941Orientation.signs 5 0x21b3b253215353b1b231) = box19941_19_gram213_run0 :=
  box19941_19_gram213_run0_eq

def box19941_19_gram213 : Tree 12 := .close 5 0x21b3b253215353b1b231
private theorem box19941_19_gram213_checked : box19941_19_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram197_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram213_run (by decide +kernel)

def box19941_19_gram197 : Tree 12 := .split 1 0xb251 3 11 (-92719166090921) box19941_19_gram198 box19941_19_gram213
theorem box19941_19_gram197_checked : box19941_19_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram196_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram197_run box19941_19_gram197_left_eq box19941_19_gram197_right_eq box19941_19_gram198_checked box19941_19_gram213_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
