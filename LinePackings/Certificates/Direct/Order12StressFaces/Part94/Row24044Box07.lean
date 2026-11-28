module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 24044 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box24044_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row24044Pattern row24044Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box24044_7_start : Option (Grid 12) := box24044_7_startRows.map Grid.ofRows
private theorem box24044_7_start_eq : (some (angleStart row24044Pattern row24044Cuts (208590549928640, 208959985835573))) = box24044_7_start := by decide +kernel

private def box24044_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_7_start.bind (run row24044Orientation.signs 15 0x324043212130425332408051432150212130321085b1b041214021303210))).map Grid.toRows)
private def box24044_7_gram0_run0 : Option (Grid 12) := box24044_7_gram0_run0Rows.map Grid.ofRows
private theorem box24044_7_gram0_run0_eq : (box24044_7_start.bind (run row24044Orientation.signs 15 0x324043212130425332408051432150212130321085b1b041214021303210)) = box24044_7_gram0_run0 := by decide +kernel

private theorem box24044_7_gram0_run : box24044_7_start.bind (run row24044Orientation.signs 15 0x324043212130425332408051432150212130321085b1b041214021303210) = box24044_7_gram0_run0 :=
  box24044_7_gram0_run0_eq

private def box24044_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_7_gram0_run0 0 0 3 11 (-123018444948496) false).map Grid.toRows)
private def box24044_7_gram0_left : Option (Grid 12) := box24044_7_gram0_leftRows.map Grid.ofRows
private theorem box24044_7_gram0_left_eq : splitChild? row24044Orientation.signs box24044_7_gram0_run0 0 0 3 11 (-123018444948496) false = box24044_7_gram0_left := by decide +kernel

private def box24044_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_7_gram0_run0 0 0 3 11 (-123018444948496) true).map Grid.toRows)
private def box24044_7_gram0_right : Option (Grid 12) := box24044_7_gram0_rightRows.map Grid.ofRows
private theorem box24044_7_gram0_right_eq : splitChild? row24044Orientation.signs box24044_7_gram0_run0 0 0 3 11 (-123018444948496) true = box24044_7_gram0_right := by decide +kernel

private def box24044_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_7_gram0_left.bind (run row24044Orientation.signs 2 0x50b1b031))).map Grid.toRows)
private def box24044_7_gram1_run0 : Option (Grid 12) := box24044_7_gram1_run0Rows.map Grid.ofRows
private theorem box24044_7_gram1_run0_eq : (box24044_7_gram0_left.bind (run row24044Orientation.signs 2 0x50b1b031)) = box24044_7_gram1_run0 := by decide +kernel

private theorem box24044_7_gram1_run : box24044_7_gram0_left.bind (run row24044Orientation.signs 2 0x50b1b031) = box24044_7_gram1_run0 :=
  box24044_7_gram1_run0_eq

private def box24044_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_7_gram1_run0 0 0 3 11 (-138994011648766) false).map Grid.toRows)
private def box24044_7_gram1_left : Option (Grid 12) := box24044_7_gram1_leftRows.map Grid.ofRows
private theorem box24044_7_gram1_left_eq : splitChild? row24044Orientation.signs box24044_7_gram1_run0 0 0 3 11 (-138994011648766) false = box24044_7_gram1_left := by decide +kernel

private def box24044_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_7_gram1_run0 0 0 3 11 (-138994011648766) true).map Grid.toRows)
private def box24044_7_gram1_right : Option (Grid 12) := box24044_7_gram1_rightRows.map Grid.ofRows
private theorem box24044_7_gram1_right_eq : splitChild? row24044Orientation.signs box24044_7_gram1_run0 0 0 3 11 (-138994011648766) true = box24044_7_gram1_right := by decide +kernel

private def box24044_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_7_gram1_left.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_7_gram2_run0 : Option (Grid 12) := box24044_7_gram2_run0Rows.map Grid.ofRows
private theorem box24044_7_gram2_run0_eq : (box24044_7_gram1_left.bind (run row24044Orientation.signs 1 0xb031)) = box24044_7_gram2_run0 := by decide +kernel

private theorem box24044_7_gram2_run : box24044_7_gram1_left.bind (run row24044Orientation.signs 1 0xb031) = box24044_7_gram2_run0 :=
  box24044_7_gram2_run0_eq

def box24044_7_gram2 : Tree 12 := .close 1 0xb031
private theorem box24044_7_gram2_checked : box24044_7_gram2.checkToFrom row24044Orientation.signs (fun _ => false) box24044_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box24044_7_gram2_run (by decide +kernel)

private def box24044_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_7_gram1_right.bind (run row24044Orientation.signs 32 0x649084934051432150212130324042534051432150212130a875324085b140514321502194b0213081939183908342539543324098b391b380b3b083425380b1b0514051432150212130))).map Grid.toRows)
private def box24044_7_gram3_run0 : Option (Grid 12) := box24044_7_gram3_run0Rows.map Grid.ofRows
private theorem box24044_7_gram3_run0_eq : (box24044_7_gram1_right.bind (run row24044Orientation.signs 32 0x649084934051432150212130324042534051432150212130a875324085b140514321502194b0213081939183908342539543324098b391b380b3b083425380b1b0514051432150212130)) = box24044_7_gram3_run0 := by decide +kernel

private def box24044_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_7_gram3_run0.bind (run row24044Orientation.signs 5 0x64908493405143215021))).map Grid.toRows)
private def box24044_7_gram3_run32 : Option (Grid 12) := box24044_7_gram3_run32Rows.map Grid.ofRows
private theorem box24044_7_gram3_run32_eq : (box24044_7_gram3_run0.bind (run row24044Orientation.signs 5 0x64908493405143215021)) = box24044_7_gram3_run32 := by decide +kernel

private theorem box24044_7_gram3_run : box24044_7_gram1_right.bind (run row24044Orientation.signs 37 0x649084934051432150212130324042534051432150212130a875324085b140514321502194b0213081939183908342539543324098b391b380b3b083425380b1b0514051432150212130) = box24044_7_gram3_run32 :=
  run_from_eq row24044Orientation.signs 32 5 0x649084934051432150212130324042534051432150212130a875324085b140514321502194b0213081939183908342539543324098b391b380b3b083425380b1b0514051432150212130 box24044_7_gram3_run0_eq (box24044_7_gram3_run32_eq)

private def box24044_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_7_gram3_run32 0 0 3 11 (-131006228298631) false).map Grid.toRows)
private def box24044_7_gram3_left : Option (Grid 12) := box24044_7_gram3_leftRows.map Grid.ofRows
private theorem box24044_7_gram3_left_eq : splitChild? row24044Orientation.signs box24044_7_gram3_run32 0 0 3 11 (-131006228298631) false = box24044_7_gram3_left := by decide +kernel

private def box24044_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_7_gram3_run32 0 0 3 11 (-131006228298631) true).map Grid.toRows)
private def box24044_7_gram3_right : Option (Grid 12) := box24044_7_gram3_rightRows.map Grid.ofRows
private theorem box24044_7_gram3_right_eq : splitChild? row24044Orientation.signs box24044_7_gram3_run32 0 0 3 11 (-131006228298631) true = box24044_7_gram3_right := by decide +kernel

private def box24044_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_7_gram3_left.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_7_gram4_run0 : Option (Grid 12) := box24044_7_gram4_run0Rows.map Grid.ofRows
private theorem box24044_7_gram4_run0_eq : (box24044_7_gram3_left.bind (run row24044Orientation.signs 1 0xb031)) = box24044_7_gram4_run0 := by decide +kernel

private theorem box24044_7_gram4_run : box24044_7_gram3_left.bind (run row24044Orientation.signs 1 0xb031) = box24044_7_gram4_run0 :=
  box24044_7_gram4_run0_eq

def box24044_7_gram4 : Tree 12 := .close 1 0xb031
private theorem box24044_7_gram4_checked : box24044_7_gram4.checkToFrom row24044Orientation.signs (fun _ => false) box24044_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box24044_7_gram4_run (by decide +kernel)

private def box24044_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_7_gram3_right.bind (run row24044Orientation.signs 32 0x43a663a4a394a342432194b064906390a96032402130a087a296a2b5a985a385a875ba8442532153a3727532703295b185b1a0b14051432194b0924032402130a2b57385a875a1b4ba84a964a0548493819391839083425385b184b150b1b25140514321502194b0324098b391b381b380b3b0834253215353b1))).map Grid.toRows)
private def box24044_7_gram5_run0 : Option (Grid 12) := box24044_7_gram5_run0Rows.map Grid.ofRows
private theorem box24044_7_gram5_run0_eq : (box24044_7_gram3_right.bind (run row24044Orientation.signs 32 0x43a663a4a394a342432194b064906390a96032402130a087a296a2b5a985a385a875ba8442532153a3727532703295b185b1a0b14051432194b0924032402130a2b57385a875a1b4ba84a964a0548493819391839083425385b184b150b1b25140514321502194b0324098b391b381b380b3b0834253215353b1)) = box24044_7_gram5_run0 := by decide +kernel

private def box24044_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_7_gram5_run0.bind (run row24044Orientation.signs 29 0x43a663a4a394a342432194b064906390a96032402130a087a296a2b5a985a385a875ba8442532153a3727532703295b185b1a0b14051432194b0))).map Grid.toRows)
private def box24044_7_gram5_run32 : Option (Grid 12) := box24044_7_gram5_run32Rows.map Grid.ofRows
private theorem box24044_7_gram5_run32_eq : (box24044_7_gram5_run0.bind (run row24044Orientation.signs 29 0x43a663a4a394a342432194b064906390a96032402130a087a296a2b5a985a385a875ba8442532153a3727532703295b185b1a0b14051432194b0)) = box24044_7_gram5_run32 := by decide +kernel

private theorem box24044_7_gram5_run : box24044_7_gram3_right.bind (run row24044Orientation.signs 61 0x43a663a4a394a342432194b064906390a96032402130a087a296a2b5a985a385a875ba8442532153a3727532703295b185b1a0b14051432194b0924032402130a2b57385a875a1b4ba84a964a0548493819391839083425385b184b150b1b25140514321502194b0324098b391b381b380b3b0834253215353b1) = box24044_7_gram5_run32 :=
  run_from_eq row24044Orientation.signs 32 29 0x43a663a4a394a342432194b064906390a96032402130a087a296a2b5a985a385a875ba8442532153a3727532703295b185b1a0b14051432194b0924032402130a2b57385a875a1b4ba84a964a0548493819391839083425385b184b150b1b25140514321502194b0324098b391b381b380b3b0834253215353b1 box24044_7_gram5_run0_eq (box24044_7_gram5_run32_eq)

def box24044_7_gram5 : Tree 12 := .close 61 0x43a663a4a394a342432194b064906390a96032402130a087a296a2b5a985a385a875ba8442532153a3727532703295b185b1a0b14051432194b0924032402130a2b57385a875a1b4ba84a964a0548493819391839083425385b184b150b1b25140514321502194b0324098b391b381b380b3b0834253215353b1
private theorem box24044_7_gram5_checked : box24044_7_gram5.checkToFrom row24044Orientation.signs (fun _ => false) box24044_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box24044_7_gram5_run (by decide +kernel)

def box24044_7_gram3 : Tree 12 := .split 37 0x649084934051432150212130324042534051432150212130a875324085b140514321502194b0213081939183908342539543324098b391b380b3b083425380b1b0514051432150212130 3 11 (-131006228298631) box24044_7_gram4 box24044_7_gram5
private theorem box24044_7_gram3_checked : box24044_7_gram3.checkToFrom row24044Orientation.signs (fun _ => false) box24044_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box24044_7_gram3_run box24044_7_gram3_left_eq box24044_7_gram3_right_eq box24044_7_gram4_checked box24044_7_gram5_checked

def box24044_7_gram1 : Tree 12 := .split 2 0x50b1b031 3 11 (-138994011648766) box24044_7_gram2 box24044_7_gram3
private theorem box24044_7_gram1_checked : box24044_7_gram1.checkToFrom row24044Orientation.signs (fun _ => false) box24044_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box24044_7_gram1_run box24044_7_gram1_left_eq box24044_7_gram1_right_eq box24044_7_gram2_checked box24044_7_gram3_checked

private def box24044_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_7_gram0_right.bind (run row24044Orientation.signs 26 0x4253b05140514321502121402130324042538432405143215021324021304321324021408253425380b1b0514051432150212130))).map Grid.toRows)
private def box24044_7_gram6_run0 : Option (Grid 12) := box24044_7_gram6_run0Rows.map Grid.ofRows
private theorem box24044_7_gram6_run0_eq : (box24044_7_gram0_right.bind (run row24044Orientation.signs 26 0x4253b05140514321502121402130324042538432405143215021324021304321324021408253425380b1b0514051432150212130)) = box24044_7_gram6_run0 := by decide +kernel

private theorem box24044_7_gram6_run : box24044_7_gram0_right.bind (run row24044Orientation.signs 26 0x4253b05140514321502121402130324042538432405143215021324021304321324021408253425380b1b0514051432150212130) = box24044_7_gram6_run0 :=
  box24044_7_gram6_run0_eq

private def box24044_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_7_gram6_run0 0 0 3 11 (-106663334424140) false).map Grid.toRows)
private def box24044_7_gram6_left : Option (Grid 12) := box24044_7_gram6_leftRows.map Grid.ofRows
private theorem box24044_7_gram6_left_eq : splitChild? row24044Orientation.signs box24044_7_gram6_run0 0 0 3 11 (-106663334424140) false = box24044_7_gram6_left := by decide +kernel

private def box24044_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_7_gram6_run0 0 0 3 11 (-106663334424140) true).map Grid.toRows)
private def box24044_7_gram6_right : Option (Grid 12) := box24044_7_gram6_rightRows.map Grid.ofRows
private theorem box24044_7_gram6_right_eq : splitChild? row24044Orientation.signs box24044_7_gram6_run0 0 0 3 11 (-106663334424140) true = box24044_7_gram6_right := by decide +kernel

private def box24044_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_7_gram6_left.bind (run row24044Orientation.signs 32 0x8076867585b476a47094869364939043659265726372607297627462764275328432703295b1435194b091b0649092403240742063b964a774a6738576a482534253954392439143904376427532743253b143b1405194b064b0b69064903240742053104310738580b3908385b184b180b150b140b1b03198b381b3b08370323240))).map Grid.toRows)
private def box24044_7_gram7_run0 : Option (Grid 12) := box24044_7_gram7_run0Rows.map Grid.ofRows
private theorem box24044_7_gram7_run0_eq : (box24044_7_gram6_left.bind (run row24044Orientation.signs 32 0x8076867585b476a47094869364939043659265726372607297627462764275328432703295b1435194b091b0649092403240742063b964a774a6738576a482534253954392439143904376427532743253b143b1405194b064b0b69064903240742053104310738580b3908385b184b180b150b140b1b03198b381b3b08370323240)) = box24044_7_gram7_run0 := by decide +kernel

private def box24044_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_7_gram7_run0.bind (run row24044Orientation.signs 32 0x8076867585b476a47094869364939043659265726372607297627462764275328432703295b1435194b091b0649092403240742063b964a774a6738576a482534253))).map Grid.toRows)
private def box24044_7_gram7_run32 : Option (Grid 12) := box24044_7_gram7_run32Rows.map Grid.ofRows
private theorem box24044_7_gram7_run32_eq : (box24044_7_gram7_run0.bind (run row24044Orientation.signs 32 0x8076867585b476a47094869364939043659265726372607297627462764275328432703295b1435194b091b0649092403240742063b964a774a6738576a482534253)) = box24044_7_gram7_run32 := by decide +kernel

private def box24044_7_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_7_gram7_run32.bind (run row24044Orientation.signs 1 0x8076))).map Grid.toRows)
private def box24044_7_gram7_run64 : Option (Grid 12) := box24044_7_gram7_run64Rows.map Grid.ofRows
private theorem box24044_7_gram7_run64_eq : (box24044_7_gram7_run32.bind (run row24044Orientation.signs 1 0x8076)) = box24044_7_gram7_run64 := by decide +kernel

private theorem box24044_7_gram7_run : box24044_7_gram6_left.bind (run row24044Orientation.signs 65 0x8076867585b476a47094869364939043659265726372607297627462764275328432703295b1435194b091b0649092403240742063b964a774a6738576a482534253954392439143904376427532743253b143b1405194b064b0b69064903240742053104310738580b3908385b184b180b150b140b1b03198b381b3b08370323240) = box24044_7_gram7_run64 :=
  run_from_eq row24044Orientation.signs 32 33 0x8076867585b476a47094869364939043659265726372607297627462764275328432703295b1435194b091b0649092403240742063b964a774a6738576a482534253954392439143904376427532743253b143b1405194b064b0b69064903240742053104310738580b3908385b184b180b150b140b1b03198b381b3b08370323240 box24044_7_gram7_run0_eq (run_from_eq row24044Orientation.signs 32 1 0x8076867585b476a47094869364939043659265726372607297627462764275328432703295b1435194b091b0649092403240742063b964a774a6738576a482534253 box24044_7_gram7_run32_eq (box24044_7_gram7_run64_eq))

def box24044_7_gram7 : Tree 12 := .close 65 0x8076867585b476a47094869364939043659265726372607297627462764275328432703295b1435194b091b0649092403240742063b964a774a6738576a482534253954392439143904376427532743253b143b1405194b064b0b69064903240742053104310738580b3908385b184b180b150b140b1b03198b381b3b08370323240
private theorem box24044_7_gram7_checked : box24044_7_gram7.checkToFrom row24044Orientation.signs (fun _ => false) box24044_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box24044_7_gram7_run (by decide +kernel)

private def box24044_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_7_gram6_right.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_7_gram8_run0 : Option (Grid 12) := box24044_7_gram8_run0Rows.map Grid.ofRows
private theorem box24044_7_gram8_run0_eq : (box24044_7_gram6_right.bind (run row24044Orientation.signs 1 0xb031)) = box24044_7_gram8_run0 := by decide +kernel

private theorem box24044_7_gram8_run : box24044_7_gram6_right.bind (run row24044Orientation.signs 1 0xb031) = box24044_7_gram8_run0 :=
  box24044_7_gram8_run0_eq

def box24044_7_gram8 : Tree 12 := .close 1 0xb031
private theorem box24044_7_gram8_checked : box24044_7_gram8.checkToFrom row24044Orientation.signs (fun _ => false) box24044_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box24044_7_gram8_run (by decide +kernel)

def box24044_7_gram6 : Tree 12 := .split 26 0x4253b05140514321502121402130324042538432405143215021324021304321324021408253425380b1b0514051432150212130 3 11 (-106663334424140) box24044_7_gram7 box24044_7_gram8
private theorem box24044_7_gram6_checked : box24044_7_gram6.checkToFrom row24044Orientation.signs (fun _ => false) box24044_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box24044_7_gram6_run box24044_7_gram6_left_eq box24044_7_gram6_right_eq box24044_7_gram7_checked box24044_7_gram8_checked

def box24044_7_gram0 : Tree 12 := .split 15 0x324043212130425332408051432150212130321085b1b041214021303210 3 11 (-123018444948496) box24044_7_gram1 box24044_7_gram6
private theorem box24044_7_gram0_checked : box24044_7_gram0.checkToFrom row24044Orientation.signs (fun _ => false) box24044_7_start = true :=
  Tree.checkToFrom_split_eq box24044_7_gram0_run box24044_7_gram0_left_eq box24044_7_gram0_right_eq box24044_7_gram1_checked box24044_7_gram6_checked

def box24044_7 : CoherenceTree 12 := .box box24044_7_gram0

theorem box24044_7_checked : box24044_7.withAngles row24044Pattern row24044Orientation.signs row24044Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row24044Pattern) (s := row24044Orientation.signs) (cuts := row24044Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box24044_7_gram0)
    box24044_7_start_eq box24044_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
