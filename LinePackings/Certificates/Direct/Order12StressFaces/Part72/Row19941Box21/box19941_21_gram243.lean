module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

/-! # Gram checks for row 19941 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_21_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram242_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_21_gram243_run0 : Option (Grid 12) := box19941_21_gram243_run0Rows.map Grid.ofRows
private theorem box19941_21_gram243_run0_eq : (box19941_21_gram242_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_21_gram243_run0 := by decide +kernel

private theorem box19941_21_gram243_run : box19941_21_gram242_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_21_gram243_run0 :=
  box19941_21_gram243_run0_eq

private def box19941_21_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram243_run0 0 0 3 11 (-93538505663266) false).map Grid.toRows)
private def box19941_21_gram243_left : Option (Grid 12) := box19941_21_gram243_leftRows.map Grid.ofRows
private theorem box19941_21_gram243_left_eq : splitChild? row19941Orientation.signs box19941_21_gram243_run0 0 0 3 11 (-93538505663266) false = box19941_21_gram243_left := by decide +kernel

private def box19941_21_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram243_run0 0 0 3 11 (-93538505663266) true).map Grid.toRows)
private def box19941_21_gram243_right : Option (Grid 12) := box19941_21_gram243_rightRows.map Grid.ofRows
private theorem box19941_21_gram243_right_eq : splitChild? row19941Orientation.signs box19941_21_gram243_run0 0 0 3 11 (-93538505663266) true = box19941_21_gram243_right := by decide +kernel

private theorem box19941_21_gram244_run : box19941_21_gram243_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram243_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram243_left

private def box19941_21_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram243_left 0 0 4 11 (47813236682661) false).map Grid.toRows)
private def box19941_21_gram244_left : Option (Grid 12) := box19941_21_gram244_leftRows.map Grid.ofRows
private theorem box19941_21_gram244_left_eq : splitChild? row19941Orientation.signs box19941_21_gram243_left 0 0 4 11 (47813236682661) false = box19941_21_gram244_left := by decide +kernel

private def box19941_21_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram243_left 0 0 4 11 (47813236682661) true).map Grid.toRows)
private def box19941_21_gram244_right : Option (Grid 12) := box19941_21_gram244_rightRows.map Grid.ofRows
private theorem box19941_21_gram244_right_eq : splitChild? row19941Orientation.signs box19941_21_gram243_left 0 0 4 11 (47813236682661) true = box19941_21_gram244_right := by decide +kernel

private def box19941_21_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram244_left.bind (run row19941Orientation.signs 3 0x435143ba54b1))).map Grid.toRows)
private def box19941_21_gram245_run0 : Option (Grid 12) := box19941_21_gram245_run0Rows.map Grid.ofRows
private theorem box19941_21_gram245_run0_eq : (box19941_21_gram244_left.bind (run row19941Orientation.signs 3 0x435143ba54b1)) = box19941_21_gram245_run0 := by decide +kernel

private theorem box19941_21_gram245_run : box19941_21_gram244_left.bind (run row19941Orientation.signs 3 0x435143ba54b1) = box19941_21_gram245_run0 :=
  box19941_21_gram245_run0_eq

private def box19941_21_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram245_run0 0 0 1 11 (82107188418114) false).map Grid.toRows)
private def box19941_21_gram245_left : Option (Grid 12) := box19941_21_gram245_leftRows.map Grid.ofRows
private theorem box19941_21_gram245_left_eq : splitChild? row19941Orientation.signs box19941_21_gram245_run0 0 0 1 11 (82107188418114) false = box19941_21_gram245_left := by decide +kernel

private def box19941_21_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram245_run0 0 0 1 11 (82107188418114) true).map Grid.toRows)
private def box19941_21_gram245_right : Option (Grid 12) := box19941_21_gram245_rightRows.map Grid.ofRows
private theorem box19941_21_gram245_right_eq : splitChild? row19941Orientation.signs box19941_21_gram245_run0 0 0 1 11 (82107188418114) true = box19941_21_gram245_right := by decide +kernel

private def box19941_21_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram245_left.bind (run row19941Orientation.signs 32 0xa064a6b364b063b0b6a0b640b630a63063203210a0b460b42153b65260526532b671b25164502150b7306520632061203210a0b3b7a32153a0436052653270b150b140b1a3415341b0316520a1b450b4b04354b143b1b051))).map Grid.toRows)
private def box19941_21_gram246_run0 : Option (Grid 12) := box19941_21_gram246_run0Rows.map Grid.ofRows
private theorem box19941_21_gram246_run0_eq : (box19941_21_gram245_left.bind (run row19941Orientation.signs 32 0xa064a6b364b063b0b6a0b640b630a63063203210a0b460b42153b65260526532b671b25164502150b7306520632061203210a0b3b7a32153a0436052653270b150b140b1a3415341b0316520a1b450b4b04354b143b1b051)) = box19941_21_gram246_run0 := by decide +kernel

private def box19941_21_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram246_run0.bind (run row19941Orientation.signs 12 0xa064a6b364b063b0b6a0b640b630a63063203210a0b460b4))).map Grid.toRows)
private def box19941_21_gram246_run32 : Option (Grid 12) := box19941_21_gram246_run32Rows.map Grid.ofRows
private theorem box19941_21_gram246_run32_eq : (box19941_21_gram246_run0.bind (run row19941Orientation.signs 12 0xa064a6b364b063b0b6a0b640b630a63063203210a0b460b4)) = box19941_21_gram246_run32 := by decide +kernel

private theorem box19941_21_gram246_run : box19941_21_gram245_left.bind (run row19941Orientation.signs 44 0xa064a6b364b063b0b6a0b640b630a63063203210a0b460b42153b65260526532b671b25164502150b7306520632061203210a0b3b7a32153a0436052653270b150b140b1a3415341b0316520a1b450b4b04354b143b1b051) = box19941_21_gram246_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0xa064a6b364b063b0b6a0b640b630a63063203210a0b460b42153b65260526532b671b25164502150b7306520632061203210a0b3b7a32153a0436052653270b150b140b1a3415341b0316520a1b450b4b04354b143b1b051 box19941_21_gram246_run0_eq (box19941_21_gram246_run32_eq)

def box19941_21_gram246 : Tree 12 := .close 44 0xa064a6b364b063b0b6a0b640b630a63063203210a0b460b42153b65260526532b671b25164502150b7306520632061203210a0b3b7a32153a0436052653270b150b140b1a3415341b0316520a1b450b4b04354b143b1b051
private theorem box19941_21_gram246_checked : box19941_21_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram245_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram246_run (by decide +kernel)

private def box19941_21_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram245_right.bind (run row19941Orientation.signs 22 0x70b4743070b4743070b4653274306320a0436052b04150414031b7a3a3414351a2b5a5b4a1b454b1b251b051))).map Grid.toRows)
private def box19941_21_gram247_run0 : Option (Grid 12) := box19941_21_gram247_run0Rows.map Grid.ofRows
private theorem box19941_21_gram247_run0_eq : (box19941_21_gram245_right.bind (run row19941Orientation.signs 22 0x70b4743070b4743070b4653274306320a0436052b04150414031b7a3a3414351a2b5a5b4a1b454b1b251b051)) = box19941_21_gram247_run0 := by decide +kernel

private theorem box19941_21_gram247_run : box19941_21_gram245_right.bind (run row19941Orientation.signs 22 0x70b4743070b4743070b4653274306320a0436052b04150414031b7a3a3414351a2b5a5b4a1b454b1b251b051) = box19941_21_gram247_run0 :=
  box19941_21_gram247_run0_eq

private def box19941_21_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram247_run0 0 0 3 11 (-104969822908417) false).map Grid.toRows)
private def box19941_21_gram247_left : Option (Grid 12) := box19941_21_gram247_leftRows.map Grid.ofRows
private theorem box19941_21_gram247_left_eq : splitChild? row19941Orientation.signs box19941_21_gram247_run0 0 0 3 11 (-104969822908417) false = box19941_21_gram247_left := by decide +kernel

private def box19941_21_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram247_run0 0 0 3 11 (-104969822908417) true).map Grid.toRows)
private def box19941_21_gram247_right : Option (Grid 12) := box19941_21_gram247_rightRows.map Grid.ofRows
private theorem box19941_21_gram247_right_eq : splitChild? row19941Orientation.signs box19941_21_gram247_run0 0 0 3 11 (-104969822908417) true = box19941_21_gram247_right := by decide +kernel

private def box19941_21_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram247_left.bind (run row19941Orientation.signs 32 0xb6535362653263b032a0a0b3b6a3b0a3a263a063b05163b0637070b35062b05160b45062b680a63060b48694a25364b0b680b6a7869484b064b0a6306320b6a780a3605250b1b671a051a63063206120a1b5a5b3a0b3b0736052a5b1a0b150b1a8b3a1b370b3b7a3b073))).map Grid.toRows)
private def box19941_21_gram248_run0 : Option (Grid 12) := box19941_21_gram248_run0Rows.map Grid.ofRows
private theorem box19941_21_gram248_run0_eq : (box19941_21_gram247_left.bind (run row19941Orientation.signs 32 0xb6535362653263b032a0a0b3b6a3b0a3a263a063b05163b0637070b35062b05160b45062b680a63060b48694a25364b0b680b6a7869484b064b0a6306320b6a780a3605250b1b671a051a63063206120a1b5a5b3a0b3b0736052a5b1a0b150b1a8b3a1b370b3b7a3b073)) = box19941_21_gram248_run0 := by decide +kernel

private def box19941_21_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram248_run0.bind (run row19941Orientation.signs 21 0xb6535362653263b032a0a0b3b6a3b0a3a263a063b05163b0637070b35062b05160b45062b680a63060b4))).map Grid.toRows)
private def box19941_21_gram248_run32 : Option (Grid 12) := box19941_21_gram248_run32Rows.map Grid.ofRows
private theorem box19941_21_gram248_run32_eq : (box19941_21_gram248_run0.bind (run row19941Orientation.signs 21 0xb6535362653263b032a0a0b3b6a3b0a3a263a063b05163b0637070b35062b05160b45062b680a63060b4)) = box19941_21_gram248_run32 := by decide +kernel

private theorem box19941_21_gram248_run : box19941_21_gram247_left.bind (run row19941Orientation.signs 53 0xb6535362653263b032a0a0b3b6a3b0a3a263a063b05163b0637070b35062b05160b45062b680a63060b48694a25364b0b680b6a7869484b064b0a6306320b6a780a3605250b1b671a051a63063206120a1b5a5b3a0b3b0736052a5b1a0b150b1a8b3a1b370b3b7a3b073) = box19941_21_gram248_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0xb6535362653263b032a0a0b3b6a3b0a3a263a063b05163b0637070b35062b05160b45062b680a63060b48694a25364b0b680b6a7869484b064b0a6306320b6a780a3605250b1b671a051a63063206120a1b5a5b3a0b3b0736052a5b1a0b150b1a8b3a1b370b3b7a3b073 box19941_21_gram248_run0_eq (box19941_21_gram248_run32_eq)

def box19941_21_gram248 : Tree 12 := .close 53 0xb6535362653263b032a0a0b3b6a3b0a3a263a063b05163b0637070b35062b05160b45062b680a63060b48694a25364b0b680b6a7869484b064b0a6306320b6a780a3605250b1b671a051a63063206120a1b5a5b3a0b3b0736052a5b1a0b150b1a8b3a1b370b3b7a3b073
private theorem box19941_21_gram248_checked : box19941_21_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram247_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram248_run (by decide +kernel)

private def box19941_21_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram247_right.bind (run row19941Orientation.signs 8 0x536253b15341321021b554b3b25343b1))).map Grid.toRows)
private def box19941_21_gram249_run0 : Option (Grid 12) := box19941_21_gram249_run0Rows.map Grid.ofRows
private theorem box19941_21_gram249_run0_eq : (box19941_21_gram247_right.bind (run row19941Orientation.signs 8 0x536253b15341321021b554b3b25343b1)) = box19941_21_gram249_run0 := by decide +kernel

private theorem box19941_21_gram249_run : box19941_21_gram247_right.bind (run row19941Orientation.signs 8 0x536253b15341321021b554b3b25343b1) = box19941_21_gram249_run0 :=
  box19941_21_gram249_run0_eq

def box19941_21_gram249 : Tree 12 := .close 8 0x536253b15341321021b554b3b25343b1
private theorem box19941_21_gram249_checked : box19941_21_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram247_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram249_run (by decide +kernel)

def box19941_21_gram247 : Tree 12 := .split 22 0x70b4743070b4743070b4653274306320a0436052b04150414031b7a3a3414351a2b5a5b4a1b454b1b251b051 3 11 (-104969822908417) box19941_21_gram248 box19941_21_gram249
private theorem box19941_21_gram247_checked : box19941_21_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram245_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram247_run box19941_21_gram247_left_eq box19941_21_gram247_right_eq box19941_21_gram248_checked box19941_21_gram249_checked

def box19941_21_gram245 : Tree 12 := .split 3 0x435143ba54b1 1 11 (82107188418114) box19941_21_gram246 box19941_21_gram247
private theorem box19941_21_gram245_checked : box19941_21_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram244_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram245_run box19941_21_gram245_left_eq box19941_21_gram245_right_eq box19941_21_gram246_checked box19941_21_gram247_checked

private theorem box19941_21_gram250_run : box19941_21_gram244_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram244_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram244_right

private def box19941_21_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram244_right 0 0 1 11 (82107188418114) false).map Grid.toRows)
private def box19941_21_gram250_left : Option (Grid 12) := box19941_21_gram250_leftRows.map Grid.ofRows
private theorem box19941_21_gram250_left_eq : splitChild? row19941Orientation.signs box19941_21_gram244_right 0 0 1 11 (82107188418114) false = box19941_21_gram250_left := by decide +kernel

private def box19941_21_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram244_right 0 0 1 11 (82107188418114) true).map Grid.toRows)
private def box19941_21_gram250_right : Option (Grid 12) := box19941_21_gram250_rightRows.map Grid.ofRows
private theorem box19941_21_gram250_right_eq : splitChild? row19941Orientation.signs box19941_21_gram244_right 0 0 1 11 (82107188418114) true = box19941_21_gram250_right := by decide +kernel

private def box19941_21_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram250_left.bind (run row19941Orientation.signs 6 0x75ba4351a5b454b1b051b731))).map Grid.toRows)
private def box19941_21_gram251_run0 : Option (Grid 12) := box19941_21_gram251_run0Rows.map Grid.ofRows
private theorem box19941_21_gram251_run0_eq : (box19941_21_gram250_left.bind (run row19941Orientation.signs 6 0x75ba4351a5b454b1b051b731)) = box19941_21_gram251_run0 := by decide +kernel

private theorem box19941_21_gram251_run : box19941_21_gram250_left.bind (run row19941Orientation.signs 6 0x75ba4351a5b454b1b051b731) = box19941_21_gram251_run0 :=
  box19941_21_gram251_run0_eq

private def box19941_21_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram251_run0 0 0 4 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram251_left : Option (Grid 12) := box19941_21_gram251_leftRows.map Grid.ofRows
private theorem box19941_21_gram251_left_eq : splitChild? row19941Orientation.signs box19941_21_gram251_run0 0 0 4 11 (59244553927812) false = box19941_21_gram251_left := by decide +kernel

private def box19941_21_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram251_run0 0 0 4 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram251_right : Option (Grid 12) := box19941_21_gram251_rightRows.map Grid.ofRows
private theorem box19941_21_gram251_right_eq : splitChild? row19941Orientation.signs box19941_21_gram251_run0 0 0 4 11 (59244553927812) true = box19941_21_gram251_right := by decide +kernel

private def box19941_21_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram251_left.bind (run row19941Orientation.signs 32 0x6540652060b460526532b67164b061b0b730632071bab6a770b3a6536052653250b140b1b671b031b7306320b0736052653270b150b16320b754b073605270b150b17051b341a341743075bab754b073745343517051403175ba43baa5b4a1b4b75454b17430))).map Grid.toRows)
private def box19941_21_gram252_run0 : Option (Grid 12) := box19941_21_gram252_run0Rows.map Grid.ofRows
private theorem box19941_21_gram252_run0_eq : (box19941_21_gram251_left.bind (run row19941Orientation.signs 32 0x6540652060b460526532b67164b061b0b730632071bab6a770b3a6536052653250b140b1b671b031b7306320b0736052653270b150b16320b754b073605270b150b17051b341a341743075bab754b073745343517051403175ba43baa5b4a1b4b75454b17430)) = box19941_21_gram252_run0 := by decide +kernel

private def box19941_21_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram252_run0.bind (run row19941Orientation.signs 19 0x6540652060b460526532b67164b061b0b730632071bab6a770b3a6536052653250b140b1b671))).map Grid.toRows)
private def box19941_21_gram252_run32 : Option (Grid 12) := box19941_21_gram252_run32Rows.map Grid.ofRows
private theorem box19941_21_gram252_run32_eq : (box19941_21_gram252_run0.bind (run row19941Orientation.signs 19 0x6540652060b460526532b67164b061b0b730632071bab6a770b3a6536052653250b140b1b671)) = box19941_21_gram252_run32 := by decide +kernel

private theorem box19941_21_gram252_run : box19941_21_gram251_left.bind (run row19941Orientation.signs 51 0x6540652060b460526532b67164b061b0b730632071bab6a770b3a6536052653250b140b1b671b031b7306320b0736052653270b150b16320b754b073605270b150b17051b341a341743075bab754b073745343517051403175ba43baa5b4a1b4b75454b17430) = box19941_21_gram252_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x6540652060b460526532b67164b061b0b730632071bab6a770b3a6536052653250b140b1b671b031b7306320b0736052653270b150b16320b754b073605270b150b17051b341a341743075bab754b073745343517051403175ba43baa5b4a1b4b75454b17430 box19941_21_gram252_run0_eq (box19941_21_gram252_run32_eq)

def box19941_21_gram252 : Tree 12 := .close 51 0x6540652060b460526532b67164b061b0b730632071bab6a770b3a6536052653250b140b1b671b031b7306320b0736052653270b150b16320b754b073605270b150b17051b341a341743075bab754b073745343517051403175ba43baa5b4a1b4b75454b17430
private theorem box19941_21_gram252_checked : box19941_21_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram251_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram252_run (by decide +kernel)

private def box19941_21_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram251_right.bind (run row19941Orientation.signs 32 0x71ba637561b46152653264b1b6a1b67163756152653275b16370b6a761b460b4b754a65340b1b67174bab75461526052653264b150b17031637074ba71ba60b4b754b073b671b341703174bab75461526052653264b150b140b14371637074ba71bab6a7b754b073a6536052653250b1b3417031637074ba71bab754b0734371b341703174bab75475ba74ba71bab75474ba43bab754705175ba74baa5b4a3b4a1b4b75474b154b17430))).map Grid.toRows)
private def box19941_21_gram253_run0 : Option (Grid 12) := box19941_21_gram253_run0Rows.map Grid.ofRows
private theorem box19941_21_gram253_run0_eq : (box19941_21_gram251_right.bind (run row19941Orientation.signs 32 0x71ba637561b46152653264b1b6a1b67163756152653275b16370b6a761b460b4b754a65340b1b67174bab75461526052653264b150b17031637074ba71ba60b4b754b073b671b341703174bab75461526052653264b150b140b14371637074ba71bab6a7b754b073a6536052653250b1b3417031637074ba71bab754b0734371b341703174bab75475ba74ba71bab75474ba43bab754705175ba74baa5b4a3b4a1b4b75474b154b17430)) = box19941_21_gram253_run0 := by decide +kernel

private def box19941_21_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram253_run0.bind (run row19941Orientation.signs 32 0x71ba637561b46152653264b1b6a1b67163756152653275b16370b6a761b460b4b754a65340b1b67174bab75461526052653264b150b17031637074ba71ba60b4b754b073b671b341703174bab75461526052653264b150b140b14371637074ba71bab6a7b754b073a653))).map Grid.toRows)
private def box19941_21_gram253_run32 : Option (Grid 12) := box19941_21_gram253_run32Rows.map Grid.ofRows
private theorem box19941_21_gram253_run32_eq : (box19941_21_gram253_run0.bind (run row19941Orientation.signs 32 0x71ba637561b46152653264b1b6a1b67163756152653275b16370b6a761b460b4b754a65340b1b67174bab75461526052653264b150b17031637074ba71ba60b4b754b073b671b341703174bab75461526052653264b150b140b14371637074ba71bab6a7b754b073a653)) = box19941_21_gram253_run32 := by decide +kernel

private def box19941_21_gram253_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram253_run32.bind (run row19941Orientation.signs 21 0x71ba637561b46152653264b1b6a1b67163756152653275b16370b6a761b460b4b754a65340b1b67174ba))).map Grid.toRows)
private def box19941_21_gram253_run64 : Option (Grid 12) := box19941_21_gram253_run64Rows.map Grid.ofRows
private theorem box19941_21_gram253_run64_eq : (box19941_21_gram253_run32.bind (run row19941Orientation.signs 21 0x71ba637561b46152653264b1b6a1b67163756152653275b16370b6a761b460b4b754a65340b1b67174ba)) = box19941_21_gram253_run64 := by decide +kernel

private theorem box19941_21_gram253_run : box19941_21_gram251_right.bind (run row19941Orientation.signs 85 0x71ba637561b46152653264b1b6a1b67163756152653275b16370b6a761b460b4b754a65340b1b67174bab75461526052653264b150b17031637074ba71ba60b4b754b073b671b341703174bab75461526052653264b150b140b14371637074ba71bab6a7b754b073a6536052653250b1b3417031637074ba71bab754b0734371b341703174bab75475ba74ba71bab75474ba43bab754705175ba74baa5b4a3b4a1b4b75474b154b17430) = box19941_21_gram253_run64 :=
  run_from_eq row19941Orientation.signs 32 53 0x71ba637561b46152653264b1b6a1b67163756152653275b16370b6a761b460b4b754a65340b1b67174bab75461526052653264b150b17031637074ba71ba60b4b754b073b671b341703174bab75461526052653264b150b140b14371637074ba71bab6a7b754b073a6536052653250b1b3417031637074ba71bab754b0734371b341703174bab75475ba74ba71bab75474ba43bab754705175ba74baa5b4a3b4a1b4b75474b154b17430 box19941_21_gram253_run0_eq (run_from_eq row19941Orientation.signs 32 21 0x71ba637561b46152653264b1b6a1b67163756152653275b16370b6a761b460b4b754a65340b1b67174bab75461526052653264b150b17031637074ba71ba60b4b754b073b671b341703174bab75461526052653264b150b140b14371637074ba71bab6a7b754b073a653 box19941_21_gram253_run32_eq (box19941_21_gram253_run64_eq))

private def box19941_21_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram253_run64 0 0 3 11 (-106775664811013) false).map Grid.toRows)
private def box19941_21_gram253_left : Option (Grid 12) := box19941_21_gram253_leftRows.map Grid.ofRows
private theorem box19941_21_gram253_left_eq : splitChild? row19941Orientation.signs box19941_21_gram253_run64 0 0 3 11 (-106775664811013) false = box19941_21_gram253_left := by decide +kernel

private def box19941_21_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram253_run64 0 0 3 11 (-106775664811013) true).map Grid.toRows)
private def box19941_21_gram253_right : Option (Grid 12) := box19941_21_gram253_rightRows.map Grid.ofRows
private theorem box19941_21_gram253_right_eq : splitChild? row19941Orientation.signs box19941_21_gram253_run64 0 0 3 11 (-106775664811013) true = box19941_21_gram253_right := by decide +kernel

private def box19941_21_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram253_left.bind (run row19941Orientation.signs 11 0x6540652060b46052653264b150b140b1b6a1b671b031))).map Grid.toRows)
private def box19941_21_gram254_run0 : Option (Grid 12) := box19941_21_gram254_run0Rows.map Grid.ofRows
private theorem box19941_21_gram254_run0_eq : (box19941_21_gram253_left.bind (run row19941Orientation.signs 11 0x6540652060b46052653264b150b140b1b6a1b671b031)) = box19941_21_gram254_run0 := by decide +kernel

private theorem box19941_21_gram254_run : box19941_21_gram253_left.bind (run row19941Orientation.signs 11 0x6540652060b46052653264b150b140b1b6a1b671b031) = box19941_21_gram254_run0 :=
  box19941_21_gram254_run0_eq

def box19941_21_gram254 : Tree 12 := .close 11 0x6540652060b46052653264b150b140b1b6a1b671b031
private theorem box19941_21_gram254_checked : box19941_21_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram253_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram254_run (by decide +kernel)

private def box19941_21_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram253_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_21_gram255_run0 : Option (Grid 12) := box19941_21_gram255_run0Rows.map Grid.ofRows
private theorem box19941_21_gram255_run0_eq : (box19941_21_gram253_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_21_gram255_run0 := by decide +kernel

private theorem box19941_21_gram255_run : box19941_21_gram253_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_21_gram255_run0 :=
  box19941_21_gram255_run0_eq

def box19941_21_gram255 : Tree 12 := .close 1 0xb031
private theorem box19941_21_gram255_checked : box19941_21_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram253_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram255_run (by decide +kernel)

def box19941_21_gram253 : Tree 12 := .split 85 0x71ba637561b46152653264b1b6a1b67163756152653275b16370b6a761b460b4b754a65340b1b67174bab75461526052653264b150b17031637074ba71ba60b4b754b073b671b341703174bab75461526052653264b150b140b14371637074ba71bab6a7b754b073a6536052653250b1b3417031637074ba71bab754b0734371b341703174bab75475ba74ba71bab75474ba43bab754705175ba74baa5b4a3b4a1b4b75474b154b17430 3 11 (-106775664811013) box19941_21_gram254 box19941_21_gram255
private theorem box19941_21_gram253_checked : box19941_21_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram251_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram253_run box19941_21_gram253_left_eq box19941_21_gram253_right_eq box19941_21_gram254_checked box19941_21_gram255_checked

def box19941_21_gram251 : Tree 12 := .split 6 0x75ba4351a5b454b1b051b731 4 11 (59244553927812) box19941_21_gram252 box19941_21_gram253
private theorem box19941_21_gram251_checked : box19941_21_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram250_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram251_run box19941_21_gram251_left_eq box19941_21_gram251_right_eq box19941_21_gram252_checked box19941_21_gram253_checked

private def box19941_21_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram250_right.bind (run row19941Orientation.signs 5 0xa2b5a5b4b251b051b731))).map Grid.toRows)
private def box19941_21_gram256_run0 : Option (Grid 12) := box19941_21_gram256_run0Rows.map Grid.ofRows
private theorem box19941_21_gram256_run0_eq : (box19941_21_gram250_right.bind (run row19941Orientation.signs 5 0xa2b5a5b4b251b051b731)) = box19941_21_gram256_run0 := by decide +kernel

private theorem box19941_21_gram256_run : box19941_21_gram250_right.bind (run row19941Orientation.signs 5 0xa2b5a5b4b251b051b731) = box19941_21_gram256_run0 :=
  box19941_21_gram256_run0_eq

private def box19941_21_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram256_run0 0 0 4 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram256_left : Option (Grid 12) := box19941_21_gram256_leftRows.map Grid.ofRows
private theorem box19941_21_gram256_left_eq : splitChild? row19941Orientation.signs box19941_21_gram256_run0 0 0 4 11 (59244553927812) false = box19941_21_gram256_left := by decide +kernel

private def box19941_21_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram256_run0 0 0 4 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram256_right : Option (Grid 12) := box19941_21_gram256_rightRows.map Grid.ofRows
private theorem box19941_21_gram256_right_eq : splitChild? row19941Orientation.signs box19941_21_gram256_run0 0 0 4 11 (59244553927812) true = box19941_21_gram256_right := by decide +kernel

private def box19941_21_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram256_left.bind (run row19941Orientation.signs 20 0xa65360526532a05170516320605250b1a34175ba71bab754b07374534351705175baa5b4a1b454b1))).map Grid.toRows)
private def box19941_21_gram257_run0 : Option (Grid 12) := box19941_21_gram257_run0Rows.map Grid.ofRows
private theorem box19941_21_gram257_run0_eq : (box19941_21_gram256_left.bind (run row19941Orientation.signs 20 0xa65360526532a05170516320605250b1a34175ba71bab754b07374534351705175baa5b4a1b454b1)) = box19941_21_gram257_run0 := by decide +kernel

private theorem box19941_21_gram257_run : box19941_21_gram256_left.bind (run row19941Orientation.signs 20 0xa65360526532a05170516320605250b1a34175ba71bab754b07374534351705175baa5b4a1b454b1) = box19941_21_gram257_run0 :=
  box19941_21_gram257_run0_eq

private def box19941_21_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram257_run0 0 0 3 11 (-105191686247943) false).map Grid.toRows)
private def box19941_21_gram257_left : Option (Grid 12) := box19941_21_gram257_leftRows.map Grid.ofRows
private theorem box19941_21_gram257_left_eq : splitChild? row19941Orientation.signs box19941_21_gram257_run0 0 0 3 11 (-105191686247943) false = box19941_21_gram257_left := by decide +kernel

private def box19941_21_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram257_run0 0 0 3 11 (-105191686247943) true).map Grid.toRows)
private def box19941_21_gram257_right : Option (Grid 12) := box19941_21_gram257_rightRows.map Grid.ofRows
private theorem box19941_21_gram257_right_eq : splitChild? row19941Orientation.signs box19941_21_gram257_run0 0 0 3 11 (-105191686247943) true = box19941_21_gram257_right := by decide +kernel

private def box19941_21_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram257_left.bind (run row19941Orientation.signs 32 0x60b4869464b0b680869464b0b680869464b0b680869464b0b680869464b0b6a7a63060b46532b67184b063206120a0b460b48073605250b1b6714031612043ba71bab6a787b370b3b073b731))).map Grid.toRows)
private def box19941_21_gram258_run0 : Option (Grid 12) := box19941_21_gram258_run0Rows.map Grid.ofRows
private theorem box19941_21_gram258_run0_eq : (box19941_21_gram257_left.bind (run row19941Orientation.signs 32 0x60b4869464b0b680869464b0b680869464b0b680869464b0b680869464b0b6a7a63060b46532b67184b063206120a0b460b48073605250b1b6714031612043ba71bab6a787b370b3b073b731)) = box19941_21_gram258_run0 := by decide +kernel

private def box19941_21_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram258_run0.bind (run row19941Orientation.signs 6 0x60b4869464b0b680869464b0))).map Grid.toRows)
private def box19941_21_gram258_run32 : Option (Grid 12) := box19941_21_gram258_run32Rows.map Grid.ofRows
private theorem box19941_21_gram258_run32_eq : (box19941_21_gram258_run0.bind (run row19941Orientation.signs 6 0x60b4869464b0b680869464b0)) = box19941_21_gram258_run32 := by decide +kernel

private theorem box19941_21_gram258_run : box19941_21_gram257_left.bind (run row19941Orientation.signs 38 0x60b4869464b0b680869464b0b680869464b0b680869464b0b680869464b0b6a7a63060b46532b67184b063206120a0b460b48073605250b1b6714031612043ba71bab6a787b370b3b073b731) = box19941_21_gram258_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x60b4869464b0b680869464b0b680869464b0b680869464b0b680869464b0b6a7a63060b46532b67184b063206120a0b460b48073605250b1b6714031612043ba71bab6a787b370b3b073b731 box19941_21_gram258_run0_eq (box19941_21_gram258_run32_eq)

private def box19941_21_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram258_run32 0 0 1 11 (87822847040689) false).map Grid.toRows)
private def box19941_21_gram258_left : Option (Grid 12) := box19941_21_gram258_leftRows.map Grid.ofRows
private theorem box19941_21_gram258_left_eq : splitChild? row19941Orientation.signs box19941_21_gram258_run32 0 0 1 11 (87822847040689) false = box19941_21_gram258_left := by decide +kernel

private def box19941_21_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram258_run32 0 0 1 11 (87822847040689) true).map Grid.toRows)
private def box19941_21_gram258_right : Option (Grid 12) := box19941_21_gram258_rightRows.map Grid.ofRows
private theorem box19941_21_gram258_right_eq : splitChild? row19941Orientation.signs box19941_21_gram258_run32 0 0 1 11 (87822847040689) true = box19941_21_gram258_right := by decide +kernel

private def box19941_21_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram258_left.bind (run row19941Orientation.signs 32 0xb054b06350626052653250b140b1b6a163b0613061b460b4b054b6a3b063a65350626052653264b063b0b63060b4b654653264b0b6806320b6a7a1b48694605254b150b140b1b051b73164b0b680a630))).map Grid.toRows)
private def box19941_21_gram259_run0 : Option (Grid 12) := box19941_21_gram259_run0Rows.map Grid.ofRows
private theorem box19941_21_gram259_run0_eq : (box19941_21_gram258_left.bind (run row19941Orientation.signs 32 0xb054b06350626052653250b140b1b6a163b0613061b460b4b054b6a3b063a65350626052653264b063b0b63060b4b654653264b0b6806320b6a7a1b48694605254b150b140b1b051b73164b0b680a630)) = box19941_21_gram259_run0 := by decide +kernel

private def box19941_21_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram259_run0.bind (run row19941Orientation.signs 8 0xb054b06350626052653250b140b1b6a1))).map Grid.toRows)
private def box19941_21_gram259_run32 : Option (Grid 12) := box19941_21_gram259_run32Rows.map Grid.ofRows
private theorem box19941_21_gram259_run32_eq : (box19941_21_gram259_run0.bind (run row19941Orientation.signs 8 0xb054b06350626052653250b140b1b6a1)) = box19941_21_gram259_run32 := by decide +kernel

private theorem box19941_21_gram259_run : box19941_21_gram258_left.bind (run row19941Orientation.signs 40 0xb054b06350626052653250b140b1b6a163b0613061b460b4b054b6a3b063a65350626052653264b063b0b63060b4b654653264b0b6806320b6a7a1b48694605254b150b140b1b051b73164b0b680a630) = box19941_21_gram259_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0xb054b06350626052653250b140b1b6a163b0613061b460b4b054b6a3b063a65350626052653264b063b0b63060b4b654653264b0b6806320b6a7a1b48694605254b150b140b1b051b73164b0b680a630 box19941_21_gram259_run0_eq (box19941_21_gram259_run32_eq)

def box19941_21_gram259 : Tree 12 := .close 40 0xb054b06350626052653250b140b1b6a163b0613061b460b4b054b6a3b063a65350626052653264b063b0b63060b4b654653264b0b6806320b6a7a1b48694605254b150b140b1b051b73164b0b680a630
private theorem box19941_21_gram259_checked : box19941_21_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram258_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram259_run (by decide +kernel)

private def box19941_21_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram258_right.bind (run row19941Orientation.signs 32 0x809480a3a063906260526532927197617261a3419041403163b061b07260b63061b460b49184b654a8b3817397814351a34184b064b0b680b6a7a1b4918487b381b3605254b150b1b051b731))).map Grid.toRows)
private def box19941_21_gram260_run0 : Option (Grid 12) := box19941_21_gram260_run0Rows.map Grid.ofRows
private theorem box19941_21_gram260_run0_eq : (box19941_21_gram258_right.bind (run row19941Orientation.signs 32 0x809480a3a063906260526532927197617261a3419041403163b061b07260b63061b460b49184b654a8b3817397814351a34184b064b0b680b6a7a1b4918487b381b3605254b150b1b051b731)) = box19941_21_gram260_run0 := by decide +kernel

private def box19941_21_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram260_run0.bind (run row19941Orientation.signs 6 0x809480a3a063906260526532))).map Grid.toRows)
private def box19941_21_gram260_run32 : Option (Grid 12) := box19941_21_gram260_run32Rows.map Grid.ofRows
private theorem box19941_21_gram260_run32_eq : (box19941_21_gram260_run0.bind (run row19941Orientation.signs 6 0x809480a3a063906260526532)) = box19941_21_gram260_run32 := by decide +kernel

private theorem box19941_21_gram260_run : box19941_21_gram258_right.bind (run row19941Orientation.signs 38 0x809480a3a063906260526532927197617261a3419041403163b061b07260b63061b460b49184b654a8b3817397814351a34184b064b0b680b6a7a1b4918487b381b3605254b150b1b051b731) = box19941_21_gram260_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x809480a3a063906260526532927197617261a3419041403163b061b07260b63061b460b49184b654a8b3817397814351a34184b064b0b680b6a7a1b4918487b381b3605254b150b1b051b731 box19941_21_gram260_run0_eq (box19941_21_gram260_run32_eq)

def box19941_21_gram260 : Tree 12 := .close 38 0x809480a3a063906260526532927197617261a3419041403163b061b07260b63061b460b49184b654a8b3817397814351a34184b064b0b680b6a7a1b4918487b381b3605254b150b1b051b731
private theorem box19941_21_gram260_checked : box19941_21_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram258_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram260_run (by decide +kernel)

def box19941_21_gram258 : Tree 12 := .split 38 0x60b4869464b0b680869464b0b680869464b0b680869464b0b680869464b0b6a7a63060b46532b67184b063206120a0b460b48073605250b1b6714031612043ba71bab6a787b370b3b073b731 1 11 (87822847040689) box19941_21_gram259 box19941_21_gram260
private theorem box19941_21_gram258_checked : box19941_21_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram257_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram258_run box19941_21_gram258_left_eq box19941_21_gram258_right_eq box19941_21_gram259_checked box19941_21_gram260_checked

private def box19941_21_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram257_right.bind (run row19941Orientation.signs 7 0xb453536243b1321043ba21b5b253))).map Grid.toRows)
private def box19941_21_gram261_run0 : Option (Grid 12) := box19941_21_gram261_run0Rows.map Grid.ofRows
private theorem box19941_21_gram261_run0_eq : (box19941_21_gram257_right.bind (run row19941Orientation.signs 7 0xb453536243b1321043ba21b5b253)) = box19941_21_gram261_run0 := by decide +kernel

private theorem box19941_21_gram261_run : box19941_21_gram257_right.bind (run row19941Orientation.signs 7 0xb453536243b1321043ba21b5b253) = box19941_21_gram261_run0 :=
  box19941_21_gram261_run0_eq

def box19941_21_gram261 : Tree 12 := .close 7 0xb453536243b1321043ba21b5b253
private theorem box19941_21_gram261_checked : box19941_21_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram257_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram261_run (by decide +kernel)

def box19941_21_gram257 : Tree 12 := .split 20 0xa65360526532a05170516320605250b1a34175ba71bab754b07374534351705175baa5b4a1b454b1 3 11 (-105191686247943) box19941_21_gram258 box19941_21_gram261
private theorem box19941_21_gram257_checked : box19941_21_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram256_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram257_run box19941_21_gram257_left_eq box19941_21_gram257_right_eq box19941_21_gram258_checked box19941_21_gram261_checked

private def box19941_21_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram256_right.bind (run row19941Orientation.signs 32 0x63756532637565326375653263756532637575b1b7546532632074bab7546052653250b1632074bab754b073605250b1a341703175ba74ba71bab754b0734351705175ba74baa5b4a1b454b1))).map Grid.toRows)
private def box19941_21_gram262_run0 : Option (Grid 12) := box19941_21_gram262_run0Rows.map Grid.ofRows
private theorem box19941_21_gram262_run0_eq : (box19941_21_gram256_right.bind (run row19941Orientation.signs 32 0x63756532637565326375653263756532637575b1b7546532632074bab7546052653250b1632074bab754b073605250b1a341703175ba74ba71bab754b0734351705175ba74baa5b4a1b454b1)) = box19941_21_gram262_run0 := by decide +kernel

private def box19941_21_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram262_run0.bind (run row19941Orientation.signs 6 0x637565326375653263756532))).map Grid.toRows)
private def box19941_21_gram262_run32 : Option (Grid 12) := box19941_21_gram262_run32Rows.map Grid.ofRows
private theorem box19941_21_gram262_run32_eq : (box19941_21_gram262_run0.bind (run row19941Orientation.signs 6 0x637565326375653263756532)) = box19941_21_gram262_run32 := by decide +kernel

private theorem box19941_21_gram262_run : box19941_21_gram256_right.bind (run row19941Orientation.signs 38 0x63756532637565326375653263756532637575b1b7546532632074bab7546052653250b1632074bab754b073605250b1a341703175ba74ba71bab754b0734351705175ba74baa5b4a1b454b1) = box19941_21_gram262_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x63756532637565326375653263756532637575b1b7546532632074bab7546052653250b1632074bab754b073605250b1a341703175ba74ba71bab754b0734351705175ba74baa5b4a1b454b1 box19941_21_gram262_run0_eq (box19941_21_gram262_run32_eq)

private def box19941_21_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram262_run32 0 0 3 11 (-105465546424040) false).map Grid.toRows)
private def box19941_21_gram262_left : Option (Grid 12) := box19941_21_gram262_leftRows.map Grid.ofRows
private theorem box19941_21_gram262_left_eq : splitChild? row19941Orientation.signs box19941_21_gram262_run32 0 0 3 11 (-105465546424040) false = box19941_21_gram262_left := by decide +kernel

private def box19941_21_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram262_run32 0 0 3 11 (-105465546424040) true).map Grid.toRows)
private def box19941_21_gram262_right : Option (Grid 12) := box19941_21_gram262_rightRows.map Grid.ofRows
private theorem box19941_21_gram262_right_eq : splitChild? row19941Orientation.signs box19941_21_gram262_run32 0 0 3 11 (-105465546424040) true = box19941_21_gram262_right := by decide +kernel

private def box19941_21_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram262_left.bind (run row19941Orientation.signs 32 0x63758694653264b1637561b461526532b68063758694653264b1637561526532637561b48073653264b184b0637561b487b3807361526532b6a76375b75487b36052653264b150b140b1b67174bab6a76375b073a65361526532))).map Grid.toRows)
private def box19941_21_gram263_run0 : Option (Grid 12) := box19941_21_gram263_run0Rows.map Grid.ofRows
private theorem box19941_21_gram263_run0_eq : (box19941_21_gram262_left.bind (run row19941Orientation.signs 32 0x63758694653264b1637561b461526532b68063758694653264b1637561526532637561b48073653264b184b0637561b487b3807361526532b6a76375b75487b36052653264b150b140b1b67174bab6a76375b073a65361526532)) = box19941_21_gram263_run0 := by decide +kernel

private def box19941_21_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram263_run0.bind (run row19941Orientation.signs 13 0x63758694653264b1637561b461526532b68063758694653264b1))).map Grid.toRows)
private def box19941_21_gram263_run32 : Option (Grid 12) := box19941_21_gram263_run32Rows.map Grid.ofRows
private theorem box19941_21_gram263_run32_eq : (box19941_21_gram263_run0.bind (run row19941Orientation.signs 13 0x63758694653264b1637561b461526532b68063758694653264b1)) = box19941_21_gram263_run32 := by decide +kernel

private theorem box19941_21_gram263_run : box19941_21_gram262_left.bind (run row19941Orientation.signs 45 0x63758694653264b1637561b461526532b68063758694653264b1637561526532637561b48073653264b184b0637561b487b3807361526532b6a76375b75487b36052653264b150b140b1b67174bab6a76375b073a65361526532) = box19941_21_gram263_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x63758694653264b1637561b461526532b68063758694653264b1637561526532637561b48073653264b184b0637561b487b3807361526532b6a76375b75487b36052653264b150b140b1b67174bab6a76375b073a65361526532 box19941_21_gram263_run0_eq (box19941_21_gram263_run32_eq)

private def box19941_21_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram263_run32 0 0 1 11 (87822847040689) false).map Grid.toRows)
private def box19941_21_gram263_left : Option (Grid 12) := box19941_21_gram263_leftRows.map Grid.ofRows
private theorem box19941_21_gram263_left_eq : splitChild? row19941Orientation.signs box19941_21_gram263_run32 0 0 1 11 (87822847040689) false = box19941_21_gram263_left := by decide +kernel

private def box19941_21_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram263_run32 0 0 1 11 (87822847040689) true).map Grid.toRows)
private def box19941_21_gram263_right : Option (Grid 12) := box19941_21_gram263_rightRows.map Grid.ofRows
private theorem box19941_21_gram263_right_eq : splitChild? row19941Orientation.signs box19941_21_gram263_run32 0 0 1 11 (87822847040689) true = box19941_21_gram263_right := by decide +kernel

private def box19941_21_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram263_left.bind (run row19941Orientation.signs 29 0x61ba61a7a16561b4b654a65461526532b6a164b063b061b0b630b6a7a6756375a5b4a1b460b4b754a6546052653275b154b150b140b1b051b680))).map Grid.toRows)
private def box19941_21_gram264_run0 : Option (Grid 12) := box19941_21_gram264_run0Rows.map Grid.ofRows
private theorem box19941_21_gram264_run0_eq : (box19941_21_gram263_left.bind (run row19941Orientation.signs 29 0x61ba61a7a16561b4b654a65461526532b6a164b063b061b0b630b6a7a6756375a5b4a1b460b4b754a6546052653275b154b150b140b1b051b680)) = box19941_21_gram264_run0 := by decide +kernel

private theorem box19941_21_gram264_run : box19941_21_gram263_left.bind (run row19941Orientation.signs 29 0x61ba61a7a16561b4b654a65461526532b6a164b063b061b0b630b6a7a6756375a5b4a1b460b4b754a6546052653275b154b150b140b1b051b680) = box19941_21_gram264_run0 :=
  box19941_21_gram264_run0_eq

def box19941_21_gram264 : Tree 12 := .close 29 0x61ba61a7a16561b4b654a65461526532b6a164b063b061b0b630b6a7a6756375a5b4a1b460b4b754a6546052653275b154b150b140b1b051b680
private theorem box19941_21_gram264_checked : box19941_21_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram263_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram264_run (by decide +kernel)

private def box19941_21_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram263_right.bind (run row19941Orientation.signs 24 0xb1a6a16561b4b654a654a563a65361526532a5b164b1b6a163b061b0b630b6a7b65460b3605254b150b1b671b051b731))).map Grid.toRows)
private def box19941_21_gram265_run0 : Option (Grid 12) := box19941_21_gram265_run0Rows.map Grid.ofRows
private theorem box19941_21_gram265_run0_eq : (box19941_21_gram263_right.bind (run row19941Orientation.signs 24 0xb1a6a16561b4b654a654a563a65361526532a5b164b1b6a163b061b0b630b6a7b65460b3605254b150b1b671b051b731)) = box19941_21_gram265_run0 := by decide +kernel

private theorem box19941_21_gram265_run : box19941_21_gram263_right.bind (run row19941Orientation.signs 24 0xb1a6a16561b4b654a654a563a65361526532a5b164b1b6a163b061b0b630b6a7b65460b3605254b150b1b671b051b731) = box19941_21_gram265_run0 :=
  box19941_21_gram265_run0_eq

def box19941_21_gram265 : Tree 12 := .close 24 0xb1a6a16561b4b654a654a563a65361526532a5b164b1b6a163b061b0b630b6a7b65460b3605254b150b1b671b051b731
private theorem box19941_21_gram265_checked : box19941_21_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram263_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram265_run (by decide +kernel)

def box19941_21_gram263 : Tree 12 := .split 45 0x63758694653264b1637561b461526532b68063758694653264b1637561526532637561b48073653264b184b0637561b487b3807361526532b6a76375b75487b36052653264b150b140b1b67174bab6a76375b073a65361526532 1 11 (87822847040689) box19941_21_gram264 box19941_21_gram265
private theorem box19941_21_gram263_checked : box19941_21_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram262_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram263_run box19941_21_gram263_left_eq box19941_21_gram263_right_eq box19941_21_gram264_checked box19941_21_gram265_checked

private def box19941_21_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram262_right.bind (run row19941Orientation.signs 20 0xb251b231213032a6a3b521b5a6756375a5b3a2b3a653b25353626532321021b56375b2536532a3b1))).map Grid.toRows)
private def box19941_21_gram266_run0 : Option (Grid 12) := box19941_21_gram266_run0Rows.map Grid.ofRows
private theorem box19941_21_gram266_run0_eq : (box19941_21_gram262_right.bind (run row19941Orientation.signs 20 0xb251b231213032a6a3b521b5a6756375a5b3a2b3a653b25353626532321021b56375b2536532a3b1)) = box19941_21_gram266_run0 := by decide +kernel

private theorem box19941_21_gram266_run : box19941_21_gram262_right.bind (run row19941Orientation.signs 20 0xb251b231213032a6a3b521b5a6756375a5b3a2b3a653b25353626532321021b56375b2536532a3b1) = box19941_21_gram266_run0 :=
  box19941_21_gram266_run0_eq

def box19941_21_gram266 : Tree 12 := .close 20 0xb251b231213032a6a3b521b5a6756375a5b3a2b3a653b25353626532321021b56375b2536532a3b1
private theorem box19941_21_gram266_checked : box19941_21_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram262_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram266_run (by decide +kernel)

def box19941_21_gram262 : Tree 12 := .split 38 0x63756532637565326375653263756532637575b1b7546532632074bab7546052653250b1632074bab754b073605250b1a341703175ba74ba71bab754b0734351705175ba74baa5b4a1b454b1 3 11 (-105465546424040) box19941_21_gram263 box19941_21_gram266
private theorem box19941_21_gram262_checked : box19941_21_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram256_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram262_run box19941_21_gram262_left_eq box19941_21_gram262_right_eq box19941_21_gram263_checked box19941_21_gram266_checked

def box19941_21_gram256 : Tree 12 := .split 5 0xa2b5a5b4b251b051b731 4 11 (59244553927812) box19941_21_gram257 box19941_21_gram262
private theorem box19941_21_gram256_checked : box19941_21_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram250_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram256_run box19941_21_gram256_left_eq box19941_21_gram256_right_eq box19941_21_gram257_checked box19941_21_gram262_checked

def box19941_21_gram250 : Tree 12 := .split 0 0x0 1 11 (82107188418114) box19941_21_gram251 box19941_21_gram256
private theorem box19941_21_gram250_checked : box19941_21_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram244_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram250_run box19941_21_gram250_left_eq box19941_21_gram250_right_eq box19941_21_gram251_checked box19941_21_gram256_checked

def box19941_21_gram244 : Tree 12 := .split 0 0x0 4 11 (47813236682661) box19941_21_gram245 box19941_21_gram250
private theorem box19941_21_gram244_checked : box19941_21_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram243_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram244_run box19941_21_gram244_left_eq box19941_21_gram244_right_eq box19941_21_gram245_checked box19941_21_gram250_checked

private def box19941_21_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram243_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1))).map Grid.toRows)
private def box19941_21_gram267_run0 : Option (Grid 12) := box19941_21_gram267_run0Rows.map Grid.ofRows
private theorem box19941_21_gram267_run0_eq : (box19941_21_gram243_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1)) = box19941_21_gram267_run0 := by decide +kernel

private theorem box19941_21_gram267_run : box19941_21_gram243_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1) = box19941_21_gram267_run0 :=
  box19941_21_gram267_run0_eq

def box19941_21_gram267 : Tree 12 := .close 5 0x312021b3b253215353b1
private theorem box19941_21_gram267_checked : box19941_21_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram243_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram267_run (by decide +kernel)

def box19941_21_gram243 : Tree 12 := .split 1 0xb251 3 11 (-93538505663266) box19941_21_gram244 box19941_21_gram267
theorem box19941_21_gram243_checked : box19941_21_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram242_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram243_run box19941_21_gram243_left_eq box19941_21_gram243_right_eq box19941_21_gram244_checked box19941_21_gram267_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
