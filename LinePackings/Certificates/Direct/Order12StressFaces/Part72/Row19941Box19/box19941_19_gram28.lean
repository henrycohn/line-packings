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
private theorem box19941_19_gram28_run : box19941_19_gram12_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram12_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram12_right

private def box19941_19_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram12_right 0 0 4 11 (46813935644152) false).map Grid.toRows)
private def box19941_19_gram28_left : Option (Grid 12) := box19941_19_gram28_leftRows.map Grid.ofRows
private theorem box19941_19_gram28_left_eq : splitChild? row19941Orientation.signs box19941_19_gram12_right 0 0 4 11 (46813935644152) false = box19941_19_gram28_left := by decide +kernel

private def box19941_19_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram12_right 0 0 4 11 (46813935644152) true).map Grid.toRows)
private def box19941_19_gram28_right : Option (Grid 12) := box19941_19_gram28_rightRows.map Grid.ofRows
private theorem box19941_19_gram28_right_eq : splitChild? row19941Orientation.signs box19941_19_gram12_right 0 0 4 11 (46813935644152) true = box19941_19_gram28_right := by decide +kernel

private def box19941_19_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram28_left.bind (run row19941Orientation.signs 2 0x437174b1))).map Grid.toRows)
private def box19941_19_gram29_run0 : Option (Grid 12) := box19941_19_gram29_run0Rows.map Grid.ofRows
private theorem box19941_19_gram29_run0_eq : (box19941_19_gram28_left.bind (run row19941Orientation.signs 2 0x437174b1)) = box19941_19_gram29_run0 := by decide +kernel

private theorem box19941_19_gram29_run : box19941_19_gram28_left.bind (run row19941Orientation.signs 2 0x437174b1) = box19941_19_gram29_run0 :=
  box19941_19_gram29_run0_eq

private def box19941_19_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram29_run0 0 0 1 11 (35337628032460) false).map Grid.toRows)
private def box19941_19_gram29_left : Option (Grid 12) := box19941_19_gram29_leftRows.map Grid.ofRows
private theorem box19941_19_gram29_left_eq : splitChild? row19941Orientation.signs box19941_19_gram29_run0 0 0 1 11 (35337628032460) false = box19941_19_gram29_left := by decide +kernel

private def box19941_19_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram29_run0 0 0 1 11 (35337628032460) true).map Grid.toRows)
private def box19941_19_gram29_right : Option (Grid 12) := box19941_19_gram29_rightRows.map Grid.ofRows
private theorem box19941_19_gram29_right_eq : splitChild? row19941Orientation.signs box19941_19_gram29_run0 0 0 1 11 (35337628032460) true = box19941_19_gram29_right := by decide +kernel

private def box19941_19_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram29_left.bind (run row19941Orientation.signs 7 0x81b0b65254b142b140b1b251b031))).map Grid.toRows)
private def box19941_19_gram30_run0 : Option (Grid 12) := box19941_19_gram30_run0Rows.map Grid.ofRows
private theorem box19941_19_gram30_run0_eq : (box19941_19_gram29_left.bind (run row19941Orientation.signs 7 0x81b0b65254b142b140b1b251b031)) = box19941_19_gram30_run0 := by decide +kernel

private theorem box19941_19_gram30_run : box19941_19_gram29_left.bind (run row19941Orientation.signs 7 0x81b0b65254b142b140b1b251b031) = box19941_19_gram30_run0 :=
  box19941_19_gram30_run0_eq

private def box19941_19_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram30_run0 0 0 3 11 (-127148088925997) false).map Grid.toRows)
private def box19941_19_gram30_left : Option (Grid 12) := box19941_19_gram30_leftRows.map Grid.ofRows
private theorem box19941_19_gram30_left_eq : splitChild? row19941Orientation.signs box19941_19_gram30_run0 0 0 3 11 (-127148088925997) false = box19941_19_gram30_left := by decide +kernel

private def box19941_19_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram30_run0 0 0 3 11 (-127148088925997) true).map Grid.toRows)
private def box19941_19_gram30_right : Option (Grid 12) := box19941_19_gram30_rightRows.map Grid.ofRows
private theorem box19941_19_gram30_right_eq : splitChild? row19941Orientation.signs box19941_19_gram30_run0 0 0 3 11 (-127148088925997) true = box19941_19_gram30_right := by decide +kernel

private def box19941_19_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram30_left.bind (run row19941Orientation.signs 32 0x5362653263b1534161b0b69063904390b940324093b8639460944293b9439043906293b8609490849083b9439243906264b093b8b9439243b67184b061b093b8b943803193b884b381b3425343b140b1b671b731b031))).map Grid.toRows)
private def box19941_19_gram31_run0 : Option (Grid 12) := box19941_19_gram31_run0Rows.map Grid.ofRows
private theorem box19941_19_gram31_run0_eq : (box19941_19_gram30_left.bind (run row19941Orientation.signs 32 0x5362653263b1534161b0b69063904390b940324093b8639460944293b9439043906293b8609490849083b9439243906264b093b8b9439243b67184b061b093b8b943803193b884b381b3425343b140b1b671b731b031)) = box19941_19_gram31_run0 := by decide +kernel

private def box19941_19_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram31_run0.bind (run row19941Orientation.signs 11 0x5362653263b1534161b0b69063904390b940324093b8))).map Grid.toRows)
private def box19941_19_gram31_run32 : Option (Grid 12) := box19941_19_gram31_run32Rows.map Grid.ofRows
private theorem box19941_19_gram31_run32_eq : (box19941_19_gram31_run0.bind (run row19941Orientation.signs 11 0x5362653263b1534161b0b69063904390b940324093b8)) = box19941_19_gram31_run32 := by decide +kernel

private theorem box19941_19_gram31_run : box19941_19_gram30_left.bind (run row19941Orientation.signs 43 0x5362653263b1534161b0b69063904390b940324093b8639460944293b9439043906293b8609490849083b9439243906264b093b8b9439243b67184b061b093b8b943803193b884b381b3425343b140b1b671b731b031) = box19941_19_gram31_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x5362653263b1534161b0b69063904390b940324093b8639460944293b9439043906293b8609490849083b9439243906264b093b8b9439243b67184b061b093b8b943803193b884b381b3425343b140b1b671b731b031 box19941_19_gram31_run0_eq (box19941_19_gram31_run32_eq)

def box19941_19_gram31 : Tree 12 := .close 43 0x5362653263b1534161b0b69063904390b940324093b8639460944293b9439043906293b8609490849083b9439243906264b093b8b9439243b67184b061b093b8b943803193b884b381b3425343b140b1b671b731b031
private theorem box19941_19_gram31_checked : box19941_19_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram30_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram31_run (by decide +kernel)

private def box19941_19_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram30_right.bind (run row19941Orientation.signs 32 0x321032b52153536232406395429395439243953265326320321093b82153b9439543924360526532321093b850b42153b94342b15341543121b06320b210938484b3605243b150b1b031))).map Grid.toRows)
private def box19941_19_gram32_run0 : Option (Grid 12) := box19941_19_gram32_run0Rows.map Grid.ofRows
private theorem box19941_19_gram32_run0_eq : (box19941_19_gram30_right.bind (run row19941Orientation.signs 32 0x321032b52153536232406395429395439243953265326320321093b82153b9439543924360526532321093b850b42153b94342b15341543121b06320b210938484b3605243b150b1b031)) = box19941_19_gram32_run0 := by decide +kernel

private def box19941_19_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram32_run0.bind (run row19941Orientation.signs 5 0x321032b5215353623240))).map Grid.toRows)
private def box19941_19_gram32_run32 : Option (Grid 12) := box19941_19_gram32_run32Rows.map Grid.ofRows
private theorem box19941_19_gram32_run32_eq : (box19941_19_gram32_run0.bind (run row19941Orientation.signs 5 0x321032b5215353623240)) = box19941_19_gram32_run32 := by decide +kernel

private theorem box19941_19_gram32_run : box19941_19_gram30_right.bind (run row19941Orientation.signs 37 0x321032b52153536232406395429395439243953265326320321093b82153b9439543924360526532321093b850b42153b94342b15341543121b06320b210938484b3605243b150b1b031) = box19941_19_gram32_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x321032b52153536232406395429395439243953265326320321093b82153b9439543924360526532321093b850b42153b94342b15341543121b06320b210938484b3605243b150b1b031 box19941_19_gram32_run0_eq (box19941_19_gram32_run32_eq)

def box19941_19_gram32 : Tree 12 := .close 37 0x321032b52153536232406395429395439243953265326320321093b82153b9439543924360526532321093b850b42153b94342b15341543121b06320b210938484b3605243b150b1b031
private theorem box19941_19_gram32_checked : box19941_19_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram30_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram32_run (by decide +kernel)

def box19941_19_gram30 : Tree 12 := .split 7 0x81b0b65254b142b140b1b251b031 3 11 (-127148088925997) box19941_19_gram31 box19941_19_gram32
private theorem box19941_19_gram30_checked : box19941_19_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram29_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram30_run box19941_19_gram30_left_eq box19941_19_gram30_right_eq box19941_19_gram31_checked box19941_19_gram32_checked

private def box19941_19_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram29_right.bind (run row19941Orientation.signs 32 0x64988496869486b0b640b6526052653260326351b25164b061b021303210215360526532b67161b0213063203210215360526532b671534161b063206052653243b150b184b06520431050b4b65254b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_19_gram33_run0 : Option (Grid 12) := box19941_19_gram33_run0Rows.map Grid.ofRows
private theorem box19941_19_gram33_run0_eq : (box19941_19_gram29_right.bind (run row19941Orientation.signs 32 0x64988496869486b0b640b6526052653260326351b25164b061b021303210215360526532b67161b0213063203210215360526532b671534161b063206052653243b150b184b06520431050b4b65254b140b1b671b051b731b031)) = box19941_19_gram33_run0 := by decide +kernel

private def box19941_19_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram33_run0.bind (run row19941Orientation.signs 13 0x64988496869486b0b640b6526052653260326351b25164b061b0))).map Grid.toRows)
private def box19941_19_gram33_run32 : Option (Grid 12) := box19941_19_gram33_run32Rows.map Grid.ofRows
private theorem box19941_19_gram33_run32_eq : (box19941_19_gram33_run0.bind (run row19941Orientation.signs 13 0x64988496869486b0b640b6526052653260326351b25164b061b0)) = box19941_19_gram33_run32 := by decide +kernel

private theorem box19941_19_gram33_run : box19941_19_gram29_right.bind (run row19941Orientation.signs 45 0x64988496869486b0b640b6526052653260326351b25164b061b021303210215360526532b67161b0213063203210215360526532b671534161b063206052653243b150b184b06520431050b4b65254b140b1b671b051b731b031) = box19941_19_gram33_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x64988496869486b0b640b6526052653260326351b25164b061b021303210215360526532b67161b0213063203210215360526532b671534161b063206052653243b150b184b06520431050b4b65254b140b1b671b051b731b031 box19941_19_gram33_run0_eq (box19941_19_gram33_run32_eq)

def box19941_19_gram33 : Tree 12 := .close 45 0x64988496869486b0b640b6526052653260326351b25164b061b021303210215360526532b67161b0213063203210215360526532b671534161b063206052653243b150b184b06520431050b4b65254b140b1b671b051b731b031
private theorem box19941_19_gram33_checked : box19941_19_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram29_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram33_run (by decide +kernel)

def box19941_19_gram29 : Tree 12 := .split 2 0x437174b1 1 11 (35337628032460) box19941_19_gram30 box19941_19_gram33
private theorem box19941_19_gram29_checked : box19941_19_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram28_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram29_run box19941_19_gram29_left_eq box19941_19_gram29_right_eq box19941_19_gram30_checked box19941_19_gram33_checked

private theorem box19941_19_gram34_run : box19941_19_gram28_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram28_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram28_right

private def box19941_19_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram28_right 0 0 1 11 (35337628032460) false).map Grid.toRows)
private def box19941_19_gram34_left : Option (Grid 12) := box19941_19_gram34_leftRows.map Grid.ofRows
private theorem box19941_19_gram34_left_eq : splitChild? row19941Orientation.signs box19941_19_gram28_right 0 0 1 11 (35337628032460) false = box19941_19_gram34_left := by decide +kernel

private def box19941_19_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram28_right 0 0 1 11 (35337628032460) true).map Grid.toRows)
private def box19941_19_gram34_right : Option (Grid 12) := box19941_19_gram34_rightRows.map Grid.ofRows
private theorem box19941_19_gram34_right_eq : splitChild? row19941Orientation.signs box19941_19_gram28_right 0 0 1 11 (35337628032460) true = box19941_19_gram34_right := by decide +kernel

private def box19941_19_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram34_left.bind (run row19941Orientation.signs 6 0x43b081b0b652b251b731b031))).map Grid.toRows)
private def box19941_19_gram35_run0 : Option (Grid 12) := box19941_19_gram35_run0Rows.map Grid.ofRows
private theorem box19941_19_gram35_run0_eq : (box19941_19_gram34_left.bind (run row19941Orientation.signs 6 0x43b081b0b652b251b731b031)) = box19941_19_gram35_run0 := by decide +kernel

private theorem box19941_19_gram35_run : box19941_19_gram34_left.bind (run row19941Orientation.signs 6 0x43b081b0b652b251b731b031) = box19941_19_gram35_run0 :=
  box19941_19_gram35_run0_eq

private def box19941_19_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram35_run0 0 0 3 11 (-127148088925997) false).map Grid.toRows)
private def box19941_19_gram35_left : Option (Grid 12) := box19941_19_gram35_leftRows.map Grid.ofRows
private theorem box19941_19_gram35_left_eq : splitChild? row19941Orientation.signs box19941_19_gram35_run0 0 0 3 11 (-127148088925997) false = box19941_19_gram35_left := by decide +kernel

private def box19941_19_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram35_run0 0 0 3 11 (-127148088925997) true).map Grid.toRows)
private def box19941_19_gram35_right : Option (Grid 12) := box19941_19_gram35_rightRows.map Grid.ofRows
private theorem box19941_19_gram35_right_eq : splitChild? row19941Orientation.signs box19941_19_gram35_run0 0 0 3 11 (-127148088925997) true = box19941_19_gram35_right := by decide +kernel

private def box19941_19_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram35_left.bind (run row19941Orientation.signs 8 0x63b1b671803161b081b3b671b731b031))).map Grid.toRows)
private def box19941_19_gram36_run0 : Option (Grid 12) := box19941_19_gram36_run0Rows.map Grid.ofRows
private theorem box19941_19_gram36_run0_eq : (box19941_19_gram35_left.bind (run row19941Orientation.signs 8 0x63b1b671803161b081b3b671b731b031)) = box19941_19_gram36_run0 := by decide +kernel

private theorem box19941_19_gram36_run : box19941_19_gram35_left.bind (run row19941Orientation.signs 8 0x63b1b671803161b081b3b671b731b031) = box19941_19_gram36_run0 :=
  box19941_19_gram36_run0_eq

private def box19941_19_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram36_run0 0 0 4 11 (58290243255844) false).map Grid.toRows)
private def box19941_19_gram36_left : Option (Grid 12) := box19941_19_gram36_leftRows.map Grid.ofRows
private theorem box19941_19_gram36_left_eq : splitChild? row19941Orientation.signs box19941_19_gram36_run0 0 0 4 11 (58290243255844) false = box19941_19_gram36_left := by decide +kernel

private def box19941_19_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram36_run0 0 0 4 11 (58290243255844) true).map Grid.toRows)
private def box19941_19_gram36_right : Option (Grid 12) := box19941_19_gram36_rightRows.map Grid.ofRows
private theorem box19941_19_gram36_right_eq : splitChild? row19941Orientation.signs box19941_19_gram36_run0 0 0 4 11 (58290243255844) true = box19941_19_gram36_right := by decide +kernel

private def box19941_19_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram36_left.bind (run row19941Orientation.signs 32 0x90769765609497b397539543904390629532653293b863759083b94395439243653270b193b8637571b3b943653263b161b0324075ba93b8b9436052b7a1a5b4a1b450b4938484b3425354b143b142b140b164b0))).map Grid.toRows)
private def box19941_19_gram37_run0 : Option (Grid 12) := box19941_19_gram37_run0Rows.map Grid.ofRows
private theorem box19941_19_gram37_run0_eq : (box19941_19_gram36_left.bind (run row19941Orientation.signs 32 0x90769765609497b397539543904390629532653293b863759083b94395439243653270b193b8637571b3b943653263b161b0324075ba93b8b9436052b7a1a5b4a1b450b4938484b3425354b143b142b140b164b0)) = box19941_19_gram37_run0 := by decide +kernel

private def box19941_19_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram37_run0.bind (run row19941Orientation.signs 10 0x90769765609497b3975395439043906295326532))).map Grid.toRows)
private def box19941_19_gram37_run32 : Option (Grid 12) := box19941_19_gram37_run32Rows.map Grid.ofRows
private theorem box19941_19_gram37_run32_eq : (box19941_19_gram37_run0.bind (run row19941Orientation.signs 10 0x90769765609497b3975395439043906295326532)) = box19941_19_gram37_run32 := by decide +kernel

private theorem box19941_19_gram37_run : box19941_19_gram36_left.bind (run row19941Orientation.signs 42 0x90769765609497b397539543904390629532653293b863759083b94395439243653270b193b8637571b3b943653263b161b0324075ba93b8b9436052b7a1a5b4a1b450b4938484b3425354b143b142b140b164b0) = box19941_19_gram37_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x90769765609497b397539543904390629532653293b863759083b94395439243653270b193b8637571b3b943653263b161b0324075ba93b8b9436052b7a1a5b4a1b450b4938484b3425354b143b142b140b164b0 box19941_19_gram37_run0_eq (box19941_19_gram37_run32_eq)

def box19941_19_gram37 : Tree 12 := .close 42 0x90769765609497b397539543904390629532653293b863759083b94395439243653270b193b8637571b3b943653263b161b0324075ba93b8b9436052b7a1a5b4a1b450b4938484b3425354b143b142b140b164b0
private theorem box19941_19_gram37_checked : box19941_19_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram36_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram37_run (by decide +kernel)

private def box19941_19_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram36_right.bind (run row19941Orientation.signs 32 0x409890b68496b986867560b486946052653263b1b671753161b0b6403240643075ba6498849642768675637550b48694536290626052653274b172b142b160b140b1b7a1b67184b064b061b032402130b21075ba649886756375617550b48694b67487b371b3b0737253425321536052653263b142b160b140b1b7a1b67184b064b061b032402130b21075ba617575b450b4b67471b3b0734253605265326032a5b174b142b170b1b7a1b671854164b0324074ba71baa1b450b484b3425354b143b140b1))).map Grid.toRows)
private def box19941_19_gram38_run0 : Option (Grid 12) := box19941_19_gram38_run0Rows.map Grid.ofRows
private theorem box19941_19_gram38_run0_eq : (box19941_19_gram36_right.bind (run row19941Orientation.signs 32 0x409890b68496b986867560b486946052653263b1b671753161b0b6403240643075ba6498849642768675637550b48694536290626052653274b172b142b160b140b1b7a1b67184b064b061b032402130b21075ba649886756375617550b48694b67487b371b3b0737253425321536052653263b142b160b140b1b7a1b67184b064b061b032402130b21075ba617575b450b4b67471b3b0734253605265326032a5b174b142b170b1b7a1b671854164b0324074ba71baa1b450b484b3425354b143b140b1)) = box19941_19_gram38_run0 := by decide +kernel

private def box19941_19_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram38_run0.bind (run row19941Orientation.signs 32 0x409890b68496b986867560b486946052653263b1b671753161b0b6403240643075ba6498849642768675637550b48694536290626052653274b172b142b160b140b1b7a1b67184b064b061b032402130b21075ba649886756375617550b48694b67487b371b3b0737253425321536052653263b142b160b140b1b7a1b67184b064b061b0))).map Grid.toRows)
private def box19941_19_gram38_run32 : Option (Grid 12) := box19941_19_gram38_run32Rows.map Grid.ofRows
private theorem box19941_19_gram38_run32_eq : (box19941_19_gram38_run0.bind (run row19941Orientation.signs 32 0x409890b68496b986867560b486946052653263b1b671753161b0b6403240643075ba6498849642768675637550b48694536290626052653274b172b142b160b140b1b7a1b67184b064b061b032402130b21075ba649886756375617550b48694b67487b371b3b0737253425321536052653263b142b160b140b1b7a1b67184b064b061b0)) = box19941_19_gram38_run32 := by decide +kernel

private def box19941_19_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram38_run32.bind (run row19941Orientation.signs 32 0x409890b68496b986867560b486946052653263b1b671753161b0b6403240643075ba6498849642768675637550b48694536290626052653274b172b142b160b140b1b7a1))).map Grid.toRows)
private def box19941_19_gram38_run64 : Option (Grid 12) := box19941_19_gram38_run64Rows.map Grid.ofRows
private theorem box19941_19_gram38_run64_eq : (box19941_19_gram38_run32.bind (run row19941Orientation.signs 32 0x409890b68496b986867560b486946052653263b1b671753161b0b6403240643075ba6498849642768675637550b48694536290626052653274b172b142b160b140b1b7a1)) = box19941_19_gram38_run64 := by decide +kernel

private def box19941_19_gram38_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram38_run64.bind (run row19941Orientation.signs 2 0x409890b6))).map Grid.toRows)
private def box19941_19_gram38_run96 : Option (Grid 12) := box19941_19_gram38_run96Rows.map Grid.ofRows
private theorem box19941_19_gram38_run96_eq : (box19941_19_gram38_run64.bind (run row19941Orientation.signs 2 0x409890b6)) = box19941_19_gram38_run96 := by decide +kernel

private theorem box19941_19_gram38_run : box19941_19_gram36_right.bind (run row19941Orientation.signs 98 0x409890b68496b986867560b486946052653263b1b671753161b0b6403240643075ba6498849642768675637550b48694536290626052653274b172b142b160b140b1b7a1b67184b064b061b032402130b21075ba649886756375617550b48694b67487b371b3b0737253425321536052653263b142b160b140b1b7a1b67184b064b061b032402130b21075ba617575b450b4b67471b3b0734253605265326032a5b174b142b170b1b7a1b671854164b0324074ba71baa1b450b484b3425354b143b140b1) = box19941_19_gram38_run96 :=
  run_from_eq row19941Orientation.signs 32 66 0x409890b68496b986867560b486946052653263b1b671753161b0b6403240643075ba6498849642768675637550b48694536290626052653274b172b142b160b140b1b7a1b67184b064b061b032402130b21075ba649886756375617550b48694b67487b371b3b0737253425321536052653263b142b160b140b1b7a1b67184b064b061b032402130b21075ba617575b450b4b67471b3b0734253605265326032a5b174b142b170b1b7a1b671854164b0324074ba71baa1b450b484b3425354b143b140b1 box19941_19_gram38_run0_eq (run_from_eq row19941Orientation.signs 32 34 0x409890b68496b986867560b486946052653263b1b671753161b0b6403240643075ba6498849642768675637550b48694536290626052653274b172b142b160b140b1b7a1b67184b064b061b032402130b21075ba649886756375617550b48694b67487b371b3b0737253425321536052653263b142b160b140b1b7a1b67184b064b061b0 box19941_19_gram38_run32_eq (run_from_eq row19941Orientation.signs 32 2 0x409890b68496b986867560b486946052653263b1b671753161b0b6403240643075ba6498849642768675637550b48694536290626052653274b172b142b160b140b1b7a1 box19941_19_gram38_run64_eq (box19941_19_gram38_run96_eq)))

def box19941_19_gram38 : Tree 12 := .close 98 0x409890b68496b986867560b486946052653263b1b671753161b0b6403240643075ba6498849642768675637550b48694536290626052653274b172b142b160b140b1b7a1b67184b064b061b032402130b21075ba649886756375617550b48694b67487b371b3b0737253425321536052653263b142b160b140b1b7a1b67184b064b061b032402130b21075ba617575b450b4b67471b3b0734253605265326032a5b174b142b170b1b7a1b671854164b0324074ba71baa1b450b484b3425354b143b140b1
private theorem box19941_19_gram38_checked : box19941_19_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram36_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram38_run (by decide +kernel)

def box19941_19_gram36 : Tree 12 := .split 8 0x63b1b671803161b081b3b671b731b031 4 11 (58290243255844) box19941_19_gram37 box19941_19_gram38
private theorem box19941_19_gram36_checked : box19941_19_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram35_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram36_run box19941_19_gram36_left_eq box19941_19_gram36_right_eq box19941_19_gram37_checked box19941_19_gram38_checked

private def box19941_19_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram35_right.bind (run row19941Orientation.signs 3 0x803181b3b031))).map Grid.toRows)
private def box19941_19_gram39_run0 : Option (Grid 12) := box19941_19_gram39_run0Rows.map Grid.ofRows
private theorem box19941_19_gram39_run0_eq : (box19941_19_gram35_right.bind (run row19941Orientation.signs 3 0x803181b3b031)) = box19941_19_gram39_run0 := by decide +kernel

private theorem box19941_19_gram39_run : box19941_19_gram35_right.bind (run row19941Orientation.signs 3 0x803181b3b031) = box19941_19_gram39_run0 :=
  box19941_19_gram39_run0_eq

private def box19941_19_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram39_run0 0 0 4 11 (58290243255844) false).map Grid.toRows)
private def box19941_19_gram39_left : Option (Grid 12) := box19941_19_gram39_leftRows.map Grid.ofRows
private theorem box19941_19_gram39_left_eq : splitChild? row19941Orientation.signs box19941_19_gram39_run0 0 0 4 11 (58290243255844) false = box19941_19_gram39_left := by decide +kernel

private def box19941_19_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram39_run0 0 0 4 11 (58290243255844) true).map Grid.toRows)
private def box19941_19_gram39_right : Option (Grid 12) := box19941_19_gram39_rightRows.map Grid.ofRows
private theorem box19941_19_gram39_right_eq : splitChild? row19941Orientation.signs box19941_19_gram39_run0 0 0 4 11 (58290243255844) true = box19941_19_gram39_right := by decide +kernel

private def box19941_19_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram39_left.bind (run row19941Orientation.signs 32 0x809440939062605240b193b850b46094b943924390439062b0526032903164b0b210321093b82153b9439243b0526052653260326320b210321050b49384918484b34253b052605254b143b142b140b1b671502121b0b210))).map Grid.toRows)
private def box19941_19_gram40_run0 : Option (Grid 12) := box19941_19_gram40_run0Rows.map Grid.ofRows
private theorem box19941_19_gram40_run0_eq : (box19941_19_gram39_left.bind (run row19941Orientation.signs 32 0x809440939062605240b193b850b46094b943924390439062b0526032903164b0b210321093b82153b9439243b0526052653260326320b210321050b49384918484b34253b052605254b143b142b140b1b671502121b0b210)) = box19941_19_gram40_run0 := by decide +kernel

private def box19941_19_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram40_run0.bind (run row19941Orientation.signs 12 0x809440939062605240b193b850b46094b943924390439062))).map Grid.toRows)
private def box19941_19_gram40_run32 : Option (Grid 12) := box19941_19_gram40_run32Rows.map Grid.ofRows
private theorem box19941_19_gram40_run32_eq : (box19941_19_gram40_run0.bind (run row19941Orientation.signs 12 0x809440939062605240b193b850b46094b943924390439062)) = box19941_19_gram40_run32 := by decide +kernel

private theorem box19941_19_gram40_run : box19941_19_gram39_left.bind (run row19941Orientation.signs 44 0x809440939062605240b193b850b46094b943924390439062b0526032903164b0b210321093b82153b9439243b0526052653260326320b210321050b49384918484b34253b052605254b143b142b140b1b671502121b0b210) = box19941_19_gram40_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x809440939062605240b193b850b46094b943924390439062b0526032903164b0b210321093b82153b9439243b0526052653260326320b210321050b49384918484b34253b052605254b143b142b140b1b671502121b0b210 box19941_19_gram40_run0_eq (box19941_19_gram40_run32_eq)

def box19941_19_gram40 : Tree 12 := .close 44 0x809440939062605240b193b850b46094b943924390439062b0526032903164b0b210321093b82153b9439243b0526052653260326320b210321050b49384918484b34253b052605254b143b142b140b1b671502121b0b210
private theorem box19941_19_gram40_checked : box19941_19_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram39_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram40_run (by decide +kernel)

private def box19941_19_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram39_right.bind (run row19941Orientation.signs 32 0x209692769785609487b395439243904390629532603272b142b140b1b7a121b032406430632075ba93b89276978587b371b390834253b94395439243b052603272b142b140b1b7a121b03240b21075ba93b871b342532153b943b05260526532a5b1b7a19541854150416320b2103210a1b450b4938484b39143605254b143b140b1502121b0))).map Grid.toRows)
private def box19941_19_gram41_run0 : Option (Grid 12) := box19941_19_gram41_run0Rows.map Grid.ofRows
private theorem box19941_19_gram41_run0_eq : (box19941_19_gram39_right.bind (run row19941Orientation.signs 32 0x209692769785609487b395439243904390629532603272b142b140b1b7a121b032406430632075ba93b89276978587b371b390834253b94395439243b052603272b142b140b1b7a121b03240b21075ba93b871b342532153b943b05260526532a5b1b7a19541854150416320b2103210a1b450b4938484b39143605254b143b140b1502121b0)) = box19941_19_gram41_run0 := by decide +kernel

private def box19941_19_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram41_run0.bind (run row19941Orientation.signs 32 0x209692769785609487b395439243904390629532603272b142b140b1b7a121b032406430632075ba93b89276978587b371b390834253b94395439243b052603272b142b140b1))).map Grid.toRows)
private def box19941_19_gram41_run32 : Option (Grid 12) := box19941_19_gram41_run32Rows.map Grid.ofRows
private theorem box19941_19_gram41_run32_eq : (box19941_19_gram41_run0.bind (run row19941Orientation.signs 32 0x209692769785609487b395439243904390629532603272b142b140b1b7a121b032406430632075ba93b89276978587b371b390834253b94395439243b052603272b142b140b1)) = box19941_19_gram41_run32 := by decide +kernel

private def box19941_19_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram41_run32.bind (run row19941Orientation.signs 3 0x209692769785))).map Grid.toRows)
private def box19941_19_gram41_run64 : Option (Grid 12) := box19941_19_gram41_run64Rows.map Grid.ofRows
private theorem box19941_19_gram41_run64_eq : (box19941_19_gram41_run32.bind (run row19941Orientation.signs 3 0x209692769785)) = box19941_19_gram41_run64 := by decide +kernel

private theorem box19941_19_gram41_run : box19941_19_gram39_right.bind (run row19941Orientation.signs 67 0x209692769785609487b395439243904390629532603272b142b140b1b7a121b032406430632075ba93b89276978587b371b390834253b94395439243b052603272b142b140b1b7a121b03240b21075ba93b871b342532153b943b05260526532a5b1b7a19541854150416320b2103210a1b450b4938484b39143605254b143b140b1502121b0) = box19941_19_gram41_run64 :=
  run_from_eq row19941Orientation.signs 32 35 0x209692769785609487b395439243904390629532603272b142b140b1b7a121b032406430632075ba93b89276978587b371b390834253b94395439243b052603272b142b140b1b7a121b03240b21075ba93b871b342532153b943b05260526532a5b1b7a19541854150416320b2103210a1b450b4938484b39143605254b143b140b1502121b0 box19941_19_gram41_run0_eq (run_from_eq row19941Orientation.signs 32 3 0x209692769785609487b395439243904390629532603272b142b140b1b7a121b032406430632075ba93b89276978587b371b390834253b94395439243b052603272b142b140b1 box19941_19_gram41_run32_eq (box19941_19_gram41_run64_eq))

def box19941_19_gram41 : Tree 12 := .close 67 0x209692769785609487b395439243904390629532603272b142b140b1b7a121b032406430632075ba93b89276978587b371b390834253b94395439243b052603272b142b140b1b7a121b03240b21075ba93b871b342532153b943b05260526532a5b1b7a19541854150416320b2103210a1b450b4938484b39143605254b143b140b1502121b0
private theorem box19941_19_gram41_checked : box19941_19_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram39_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram41_run (by decide +kernel)

def box19941_19_gram39 : Tree 12 := .split 3 0x803181b3b031 4 11 (58290243255844) box19941_19_gram40 box19941_19_gram41
private theorem box19941_19_gram39_checked : box19941_19_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram35_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram39_run box19941_19_gram39_left_eq box19941_19_gram39_right_eq box19941_19_gram40_checked box19941_19_gram41_checked

def box19941_19_gram35 : Tree 12 := .split 6 0x43b081b0b652b251b731b031 3 11 (-127148088925997) box19941_19_gram36 box19941_19_gram39
private theorem box19941_19_gram35_checked : box19941_19_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram34_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram35_run box19941_19_gram35_left_eq box19941_19_gram35_right_eq box19941_19_gram36_checked box19941_19_gram39_checked

private def box19941_19_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram34_right.bind (run row19941Orientation.signs 32 0x61532153b652605265326032b6716351b25161b021303210215360526532b671635161b0605265326032b671635161b0213032102153605265326032b671635161b0213032102153605265326032b671635161b0213032102153605265326032b671635161b021303210215360526532b671534161b063206052653243b150b1b671435184b043b081b06520a1b450b4b65254b140b1b051b731b031))).map Grid.toRows)
private def box19941_19_gram42_run0 : Option (Grid 12) := box19941_19_gram42_run0Rows.map Grid.ofRows
private theorem box19941_19_gram42_run0_eq : (box19941_19_gram34_right.bind (run row19941Orientation.signs 32 0x61532153b652605265326032b6716351b25161b021303210215360526532b671635161b0605265326032b671635161b0213032102153605265326032b671635161b0213032102153605265326032b671635161b0213032102153605265326032b671635161b021303210215360526532b671534161b063206052653243b150b1b671435184b043b081b06520a1b450b4b65254b140b1b051b731b031)) = box19941_19_gram42_run0 := by decide +kernel

private def box19941_19_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram42_run0.bind (run row19941Orientation.signs 32 0x61532153b652605265326032b6716351b25161b021303210215360526532b671635161b0605265326032b671635161b0213032102153605265326032b671635161b0213032102153605265326032b671635161b02130321021536052))).map Grid.toRows)
private def box19941_19_gram42_run32 : Option (Grid 12) := box19941_19_gram42_run32Rows.map Grid.ofRows
private theorem box19941_19_gram42_run32_eq : (box19941_19_gram42_run0.bind (run row19941Orientation.signs 32 0x61532153b652605265326032b6716351b25161b021303210215360526532b671635161b0605265326032b671635161b0213032102153605265326032b671635161b0213032102153605265326032b671635161b02130321021536052)) = box19941_19_gram42_run32 := by decide +kernel

private def box19941_19_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram42_run32.bind (run row19941Orientation.signs 14 0x61532153b652605265326032b6716351b25161b02130321021536052))).map Grid.toRows)
private def box19941_19_gram42_run64 : Option (Grid 12) := box19941_19_gram42_run64Rows.map Grid.ofRows
private theorem box19941_19_gram42_run64_eq : (box19941_19_gram42_run32.bind (run row19941Orientation.signs 14 0x61532153b652605265326032b6716351b25161b02130321021536052)) = box19941_19_gram42_run64 := by decide +kernel

private theorem box19941_19_gram42_run : box19941_19_gram34_right.bind (run row19941Orientation.signs 78 0x61532153b652605265326032b6716351b25161b021303210215360526532b671635161b0605265326032b671635161b0213032102153605265326032b671635161b0213032102153605265326032b671635161b0213032102153605265326032b671635161b021303210215360526532b671534161b063206052653243b150b1b671435184b043b081b06520a1b450b4b65254b140b1b051b731b031) = box19941_19_gram42_run64 :=
  run_from_eq row19941Orientation.signs 32 46 0x61532153b652605265326032b6716351b25161b021303210215360526532b671635161b0605265326032b671635161b0213032102153605265326032b671635161b0213032102153605265326032b671635161b0213032102153605265326032b671635161b021303210215360526532b671534161b063206052653243b150b1b671435184b043b081b06520a1b450b4b65254b140b1b051b731b031 box19941_19_gram42_run0_eq (run_from_eq row19941Orientation.signs 32 14 0x61532153b652605265326032b6716351b25161b021303210215360526532b671635161b0605265326032b671635161b0213032102153605265326032b671635161b0213032102153605265326032b671635161b02130321021536052 box19941_19_gram42_run32_eq (box19941_19_gram42_run64_eq))

private def box19941_19_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram42_run64 0 0 3 11 (-127148088925997) false).map Grid.toRows)
private def box19941_19_gram42_left : Option (Grid 12) := box19941_19_gram42_leftRows.map Grid.ofRows
private theorem box19941_19_gram42_left_eq : splitChild? row19941Orientation.signs box19941_19_gram42_run64 0 0 3 11 (-127148088925997) false = box19941_19_gram42_left := by decide +kernel

private def box19941_19_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram42_run64 0 0 3 11 (-127148088925997) true).map Grid.toRows)
private def box19941_19_gram42_right : Option (Grid 12) := box19941_19_gram42_rightRows.map Grid.ofRows
private theorem box19941_19_gram42_right_eq : splitChild? row19941Orientation.signs box19941_19_gram42_run64 0 0 3 11 (-127148088925997) true = box19941_19_gram42_right := by decide +kernel

private def box19941_19_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram42_left.bind (run row19941Orientation.signs 32 0xb386869463b186b084b064b061b0b680b64086946052653260b1b6716351803164b061b0321071ba84b381b361532153b6526052653243b160b1b6716351b251b73161b021303210))).map Grid.toRows)
private def box19941_19_gram43_run0 : Option (Grid 12) := box19941_19_gram43_run0Rows.map Grid.ofRows
private theorem box19941_19_gram43_run0_eq : (box19941_19_gram42_left.bind (run row19941Orientation.signs 32 0xb386869463b186b084b064b061b0b680b64086946052653260b1b6716351803164b061b0321071ba84b381b361532153b6526052653243b160b1b6716351b251b73161b021303210)) = box19941_19_gram43_run0 := by decide +kernel

private def box19941_19_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram43_run0.bind (run row19941Orientation.signs 4 0xb386869463b186b0))).map Grid.toRows)
private def box19941_19_gram43_run32 : Option (Grid 12) := box19941_19_gram43_run32Rows.map Grid.ofRows
private theorem box19941_19_gram43_run32_eq : (box19941_19_gram43_run0.bind (run row19941Orientation.signs 4 0xb386869463b186b0)) = box19941_19_gram43_run32 := by decide +kernel

private theorem box19941_19_gram43_run : box19941_19_gram42_left.bind (run row19941Orientation.signs 36 0xb386869463b186b084b064b061b0b680b64086946052653260b1b6716351803164b061b0321071ba84b381b361532153b6526052653243b160b1b6716351b251b73161b021303210) = box19941_19_gram43_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xb386869463b186b084b064b061b0b680b64086946052653260b1b6716351803164b061b0321071ba84b381b361532153b6526052653243b160b1b6716351b251b73161b021303210 box19941_19_gram43_run0_eq (box19941_19_gram43_run32_eq)

def box19941_19_gram43 : Tree 12 := .close 36 0xb386869463b186b084b064b061b0b680b64086946052653260b1b6716351803164b061b0321071ba84b381b361532153b6526052653243b160b1b6716351b251b73161b021303210
private theorem box19941_19_gram43_checked : box19941_19_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram42_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram43_run (by decide +kernel)

private def box19941_19_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram42_right.bind (run row19941Orientation.signs 8 0x536263405310605243b150b1b03164b0))).map Grid.toRows)
private def box19941_19_gram44_run0 : Option (Grid 12) := box19941_19_gram44_run0Rows.map Grid.ofRows
private theorem box19941_19_gram44_run0_eq : (box19941_19_gram42_right.bind (run row19941Orientation.signs 8 0x536263405310605243b150b1b03164b0)) = box19941_19_gram44_run0 := by decide +kernel

private theorem box19941_19_gram44_run : box19941_19_gram42_right.bind (run row19941Orientation.signs 8 0x536263405310605243b150b1b03164b0) = box19941_19_gram44_run0 :=
  box19941_19_gram44_run0_eq

def box19941_19_gram44 : Tree 12 := .close 8 0x536263405310605243b150b1b03164b0
private theorem box19941_19_gram44_checked : box19941_19_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram42_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram44_run (by decide +kernel)

def box19941_19_gram42 : Tree 12 := .split 78 0x61532153b652605265326032b6716351b25161b021303210215360526532b671635161b0605265326032b671635161b0213032102153605265326032b671635161b0213032102153605265326032b671635161b0213032102153605265326032b671635161b021303210215360526532b671534161b063206052653243b150b1b671435184b043b081b06520a1b450b4b65254b140b1b051b731b031 3 11 (-127148088925997) box19941_19_gram43 box19941_19_gram44
private theorem box19941_19_gram42_checked : box19941_19_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram34_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram42_run box19941_19_gram42_left_eq box19941_19_gram42_right_eq box19941_19_gram43_checked box19941_19_gram44_checked

def box19941_19_gram34 : Tree 12 := .split 0 0x0 1 11 (35337628032460) box19941_19_gram35 box19941_19_gram42
private theorem box19941_19_gram34_checked : box19941_19_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram28_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram34_run box19941_19_gram34_left_eq box19941_19_gram34_right_eq box19941_19_gram35_checked box19941_19_gram42_checked

def box19941_19_gram28 : Tree 12 := .split 0 0x0 4 11 (46813935644152) box19941_19_gram29 box19941_19_gram34
theorem box19941_19_gram28_checked : box19941_19_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram12_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram28_run box19941_19_gram28_left_eq box19941_19_gram28_right_eq box19941_19_gram29_checked box19941_19_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
