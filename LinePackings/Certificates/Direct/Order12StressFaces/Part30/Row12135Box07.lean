module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12135 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12135_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12135Pattern row12135Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12135_7_start : Option (Grid 12) := box12135_7_startRows.map Grid.ofRows
private theorem box12135_7_start_eq : (some (angleStart row12135Pattern row12135Cuts (206373934487043, 206743370393976))) = box12135_7_start := by decide +kernel

private def box12135_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_7_start.bind (run row12135Orientation.signs 26 0xb76582652130321065b875986497b28696b582b5b86595b865b89586b28696b5b86565b89586928696b5b385b865917465824031))).map Grid.toRows)
private def box12135_7_gram0_run0 : Option (Grid 12) := box12135_7_gram0_run0Rows.map Grid.ofRows
private theorem box12135_7_gram0_run0_eq : (box12135_7_start.bind (run row12135Orientation.signs 26 0xb76582652130321065b875986497b28696b582b5b86595b865b89586b28696b5b86565b89586928696b5b385b865917465824031)) = box12135_7_gram0_run0 := by decide +kernel

private theorem box12135_7_gram0_run : box12135_7_start.bind (run row12135Orientation.signs 26 0xb76582652130321065b875986497b28696b582b5b86595b865b89586b28696b5b86565b89586928696b5b385b865917465824031) = box12135_7_gram0_run0 :=
  box12135_7_gram0_run0_eq

private def box12135_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_7_gram0_run0 0 0 7 11 (125792703509073) false).map Grid.toRows)
private def box12135_7_gram0_left : Option (Grid 12) := box12135_7_gram0_leftRows.map Grid.ofRows
private theorem box12135_7_gram0_left_eq : splitChild? row12135Orientation.signs box12135_7_gram0_run0 0 0 7 11 (125792703509073) false = box12135_7_gram0_left := by decide +kernel

private def box12135_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_7_gram0_run0 0 0 7 11 (125792703509073) true).map Grid.toRows)
private def box12135_7_gram0_right : Option (Grid 12) := box12135_7_gram0_rightRows.map Grid.ofRows
private theorem box12135_7_gram0_right_eq : splitChild? row12135Orientation.signs box12135_7_gram0_run0 0 0 7 11 (125792703509073) true = box12135_7_gram0_right := by decide +kernel

private def box12135_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_7_gram0_left.bind (run row12135Orientation.signs 32 0x547374537543431054b75486408643a5b7658465758460848064847340316480431064bab4865486408643a58465608440316480431064ba548643a5b4758465608440316480431064ba548643a5b4758465608440316480431054868465608440316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b7548775b6))).map Grid.toRows)
private def box12135_7_gram1_run0 : Option (Grid 12) := box12135_7_gram1_run0Rows.map Grid.ofRows
private theorem box12135_7_gram1_run0_eq : (box12135_7_gram0_left.bind (run row12135Orientation.signs 32 0x547374537543431054b75486408643a5b7658465758460848064847340316480431064bab4865486408643a58465608440316480431064ba548643a5b4758465608440316480431064ba548643a5b4758465608440316480431054868465608440316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b7548775b6)) = box12135_7_gram1_run0 := by decide +kernel

private def box12135_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_7_gram1_run0.bind (run row12135Orientation.signs 32 0x547374537543431054b75486408643a5b7658465758460848064847340316480431064bab4865486408643a58465608440316480431064ba548643a5b47584656084))).map Grid.toRows)
private def box12135_7_gram1_run32 : Option (Grid 12) := box12135_7_gram1_run32Rows.map Grid.ofRows
private theorem box12135_7_gram1_run32_eq : (box12135_7_gram1_run0.bind (run row12135Orientation.signs 32 0x547374537543431054b75486408643a5b7658465758460848064847340316480431064bab4865486408643a58465608440316480431064ba548643a5b47584656084)) = box12135_7_gram1_run32 := by decide +kernel

private def box12135_7_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_7_gram1_run32.bind (run row12135Orientation.signs 1 0x5473))).map Grid.toRows)
private def box12135_7_gram1_run64 : Option (Grid 12) := box12135_7_gram1_run64Rows.map Grid.ofRows
private theorem box12135_7_gram1_run64_eq : (box12135_7_gram1_run32.bind (run row12135Orientation.signs 1 0x5473)) = box12135_7_gram1_run64 := by decide +kernel

private theorem box12135_7_gram1_run : box12135_7_gram0_left.bind (run row12135Orientation.signs 65 0x547374537543431054b75486408643a5b7658465758460848064847340316480431064bab4865486408643a58465608440316480431064ba548643a5b4758465608440316480431064ba548643a5b4758465608440316480431054868465608440316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b7548775b6) = box12135_7_gram1_run64 :=
  run_from_eq row12135Orientation.signs 32 33 0x547374537543431054b75486408643a5b7658465758460848064847340316480431064bab4865486408643a58465608440316480431064ba548643a5b4758465608440316480431064ba548643a5b4758465608440316480431054868465608440316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b7548775b6 box12135_7_gram1_run0_eq (run_from_eq row12135Orientation.signs 32 1 0x547374537543431054b75486408643a5b7658465758460848064847340316480431064bab4865486408643a58465608440316480431064ba548643a5b47584656084 box12135_7_gram1_run32_eq (box12135_7_gram1_run64_eq))

def box12135_7_gram1 : Tree 12 := .close 65 0x547374537543431054b75486408643a5b7658465758460848064847340316480431064bab4865486408643a58465608440316480431064ba548643a5b4758465608440316480431064ba548643a5b4758465608440316480431054868465608440316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b7548775b6
private theorem box12135_7_gram1_checked : box12135_7_gram1.checkToFrom row12135Orientation.signs (fun _ => false) box12135_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box12135_7_gram1_run (by decide +kernel)

private def box12135_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_7_gram0_right.bind (run row12135Orientation.signs 1 0xb497))).map Grid.toRows)
private def box12135_7_gram2_run0 : Option (Grid 12) := box12135_7_gram2_run0Rows.map Grid.ofRows
private theorem box12135_7_gram2_run0_eq : (box12135_7_gram0_right.bind (run row12135Orientation.signs 1 0xb497)) = box12135_7_gram2_run0 := by decide +kernel

private theorem box12135_7_gram2_run : box12135_7_gram0_right.bind (run row12135Orientation.signs 1 0xb497) = box12135_7_gram2_run0 :=
  box12135_7_gram2_run0_eq

private def box12135_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_7_gram2_run0 0 0 7 11 (166268036951524) false).map Grid.toRows)
private def box12135_7_gram2_left : Option (Grid 12) := box12135_7_gram2_leftRows.map Grid.ofRows
private theorem box12135_7_gram2_left_eq : splitChild? row12135Orientation.signs box12135_7_gram2_run0 0 0 7 11 (166268036951524) false = box12135_7_gram2_left := by decide +kernel

private def box12135_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_7_gram2_run0 0 0 7 11 (166268036951524) true).map Grid.toRows)
private def box12135_7_gram2_right : Option (Grid 12) := box12135_7_gram2_rightRows.map Grid.ofRows
private theorem box12135_7_gram2_right_eq : splitChild? row12135Orientation.signs box12135_7_gram2_run0 0 0 7 11 (166268036951524) true = box12135_7_gram2_right := by decide +kernel

private def box12135_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_7_gram2_left.bind (run row12135Orientation.signs 3 0xb194917474ba))).map Grid.toRows)
private def box12135_7_gram3_run0 : Option (Grid 12) := box12135_7_gram3_run0Rows.map Grid.ofRows
private theorem box12135_7_gram3_run0_eq : (box12135_7_gram2_left.bind (run row12135Orientation.signs 3 0xb194917474ba)) = box12135_7_gram3_run0 := by decide +kernel

private theorem box12135_7_gram3_run : box12135_7_gram2_left.bind (run row12135Orientation.signs 3 0xb194917474ba) = box12135_7_gram3_run0 :=
  box12135_7_gram3_run0_eq

private def box12135_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_7_gram3_run0 0 0 8 11 (-57801715395147) false).map Grid.toRows)
private def box12135_7_gram3_left : Option (Grid 12) := box12135_7_gram3_leftRows.map Grid.ofRows
private theorem box12135_7_gram3_left_eq : splitChild? row12135Orientation.signs box12135_7_gram3_run0 0 0 8 11 (-57801715395147) false = box12135_7_gram3_left := by decide +kernel

private def box12135_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_7_gram3_run0 0 0 8 11 (-57801715395147) true).map Grid.toRows)
private def box12135_7_gram3_right : Option (Grid 12) := box12135_7_gram3_rightRows.map Grid.ofRows
private theorem box12135_7_gram3_right_eq : splitChild? row12135Orientation.signs box12135_7_gram3_run0 0 0 8 11 (-57801715395147) true = box12135_7_gram3_right := by decide +kernel

private def box12135_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_7_gram3_left.bind (run row12135Orientation.signs 21 0xb29882959285b2658265956292712130321096b895b865b821b7b19772b6b786b586b28686b582b5b285))).map Grid.toRows)
private def box12135_7_gram4_run0 : Option (Grid 12) := box12135_7_gram4_run0Rows.map Grid.ofRows
private theorem box12135_7_gram4_run0_eq : (box12135_7_gram3_left.bind (run row12135Orientation.signs 21 0xb29882959285b2658265956292712130321096b895b865b821b7b19772b6b786b586b28686b582b5b285)) = box12135_7_gram4_run0 := by decide +kernel

private theorem box12135_7_gram4_run : box12135_7_gram3_left.bind (run row12135Orientation.signs 21 0xb29882959285b2658265956292712130321096b895b865b821b7b19772b6b786b586b28686b582b5b285) = box12135_7_gram4_run0 :=
  box12135_7_gram4_run0_eq

def box12135_7_gram4 : Tree 12 := .close 21 0xb29882959285b2658265956292712130321096b895b865b821b7b19772b6b786b586b28686b582b5b285
private theorem box12135_7_gram4_checked : box12135_7_gram4.checkToFrom row12135Orientation.signs (fun _ => false) box12135_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box12135_7_gram4_run (by decide +kernel)

private def box12135_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_7_gram3_right.bind (run row12135Orientation.signs 3 0xb26575b865b8))).map Grid.toRows)
private def box12135_7_gram5_run0 : Option (Grid 12) := box12135_7_gram5_run0Rows.map Grid.ofRows
private theorem box12135_7_gram5_run0_eq : (box12135_7_gram3_right.bind (run row12135Orientation.signs 3 0xb26575b865b8)) = box12135_7_gram5_run0 := by decide +kernel

private theorem box12135_7_gram5_run : box12135_7_gram3_right.bind (run row12135Orientation.signs 3 0xb26575b865b8) = box12135_7_gram5_run0 :=
  box12135_7_gram5_run0_eq

private def box12135_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_7_gram5_run0 0 0 7 11 (146030370230298) false).map Grid.toRows)
private def box12135_7_gram5_left : Option (Grid 12) := box12135_7_gram5_leftRows.map Grid.ofRows
private theorem box12135_7_gram5_left_eq : splitChild? row12135Orientation.signs box12135_7_gram5_run0 0 0 7 11 (146030370230298) false = box12135_7_gram5_left := by decide +kernel

private def box12135_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_7_gram5_run0 0 0 7 11 (146030370230298) true).map Grid.toRows)
private def box12135_7_gram5_right : Option (Grid 12) := box12135_7_gram5_rightRows.map Grid.ofRows
private theorem box12135_7_gram5_right_eq : splitChild? row12135Orientation.signs box12135_7_gram5_run0 0 0 7 11 (146030370230298) true = box12135_7_gram5_right := by decide +kernel

private def box12135_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_7_gram5_left.bind (run row12135Orientation.signs 31 0xb376b354635454a3548384734310b398408660848453934140314310408660848453403143104086845340314310403143104086846564baa6b754b775b6))).map Grid.toRows)
private def box12135_7_gram6_run0 : Option (Grid 12) := box12135_7_gram6_run0Rows.map Grid.ofRows
private theorem box12135_7_gram6_run0_eq : (box12135_7_gram5_left.bind (run row12135Orientation.signs 31 0xb376b354635454a3548384734310b398408660848453934140314310408660848453403143104086845340314310403143104086846564baa6b754b775b6)) = box12135_7_gram6_run0 := by decide +kernel

private theorem box12135_7_gram6_run : box12135_7_gram5_left.bind (run row12135Orientation.signs 31 0xb376b354635454a3548384734310b398408660848453934140314310408660848453403143104086845340314310403143104086846564baa6b754b775b6) = box12135_7_gram6_run0 :=
  box12135_7_gram6_run0_eq

def box12135_7_gram6 : Tree 12 := .close 31 0xb376b354635454a3548384734310b398408660848453934140314310408660848453403143104086845340314310403143104086846564baa6b754b775b6
private theorem box12135_7_gram6_checked : box12135_7_gram6.checkToFrom row12135Orientation.signs (fun _ => false) box12135_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box12135_7_gram6_run (by decide +kernel)

private def box12135_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_7_gram5_right.bind (run row12135Orientation.signs 19 0x74212130321042b742a74297219772b6b27192712130321021b7b194b174917474bab49772b6))).map Grid.toRows)
private def box12135_7_gram7_run0 : Option (Grid 12) := box12135_7_gram7_run0Rows.map Grid.ofRows
private theorem box12135_7_gram7_run0_eq : (box12135_7_gram5_right.bind (run row12135Orientation.signs 19 0x74212130321042b742a74297219772b6b27192712130321021b7b194b174917474bab49772b6)) = box12135_7_gram7_run0 := by decide +kernel

private theorem box12135_7_gram7_run : box12135_7_gram5_right.bind (run row12135Orientation.signs 19 0x74212130321042b742a74297219772b6b27192712130321021b7b194b174917474bab49772b6) = box12135_7_gram7_run0 :=
  box12135_7_gram7_run0_eq

def box12135_7_gram7 : Tree 12 := .close 19 0x74212130321042b742a74297219772b6b27192712130321021b7b194b174917474bab49772b6
private theorem box12135_7_gram7_checked : box12135_7_gram7.checkToFrom row12135Orientation.signs (fun _ => false) box12135_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box12135_7_gram7_run (by decide +kernel)

def box12135_7_gram5 : Tree 12 := .split 3 0xb26575b865b8 7 11 (146030370230298) box12135_7_gram6 box12135_7_gram7
private theorem box12135_7_gram5_checked : box12135_7_gram5.checkToFrom row12135Orientation.signs (fun _ => false) box12135_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box12135_7_gram5_run box12135_7_gram5_left_eq box12135_7_gram5_right_eq box12135_7_gram6_checked box12135_7_gram7_checked

def box12135_7_gram3 : Tree 12 := .split 3 0xb194917474ba 8 11 (-57801715395147) box12135_7_gram4 box12135_7_gram5
private theorem box12135_7_gram3_checked : box12135_7_gram3.checkToFrom row12135Orientation.signs (fun _ => false) box12135_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box12135_7_gram3_run box12135_7_gram3_left_eq box12135_7_gram3_right_eq box12135_7_gram4_checked box12135_7_gram5_checked

private def box12135_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_7_gram2_right.bind (run row12135Orientation.signs 32 0x80b6b0846084806484734031431064ba84b94086b476a674648074ba64ba84b960b8b476b084a674b062648064ba84b9b097b4766084a674904140316480431084b9b476b276608440316480431084b972b6b476608440316480431060844031431064baa687403143ba84b9a8b7a6b7b497b387b876))).map Grid.toRows)
private def box12135_7_gram8_run0 : Option (Grid 12) := box12135_7_gram8_run0Rows.map Grid.ofRows
private theorem box12135_7_gram8_run0_eq : (box12135_7_gram2_right.bind (run row12135Orientation.signs 32 0x80b6b0846084806484734031431064ba84b94086b476a674648074ba64ba84b960b8b476b084a674b062648064ba84b9b097b4766084a674904140316480431084b9b476b276608440316480431084b972b6b476608440316480431060844031431064baa687403143ba84b9a8b7a6b7b497b387b876)) = box12135_7_gram8_run0 := by decide +kernel

private def box12135_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_7_gram8_run0.bind (run row12135Orientation.signs 27 0x80b6b0846084806484734031431064ba84b94086b476a674648074ba64ba84b960b8b476b084a674b062648064ba84b9b097b4766084))).map Grid.toRows)
private def box12135_7_gram8_run32 : Option (Grid 12) := box12135_7_gram8_run32Rows.map Grid.ofRows
private theorem box12135_7_gram8_run32_eq : (box12135_7_gram8_run0.bind (run row12135Orientation.signs 27 0x80b6b0846084806484734031431064ba84b94086b476a674648074ba64ba84b960b8b476b084a674b062648064ba84b9b097b4766084)) = box12135_7_gram8_run32 := by decide +kernel

private theorem box12135_7_gram8_run : box12135_7_gram2_right.bind (run row12135Orientation.signs 59 0x80b6b0846084806484734031431064ba84b94086b476a674648074ba64ba84b960b8b476b084a674b062648064ba84b9b097b4766084a674904140316480431084b9b476b276608440316480431084b972b6b476608440316480431060844031431064baa687403143ba84b9a8b7a6b7b497b387b876) = box12135_7_gram8_run32 :=
  run_from_eq row12135Orientation.signs 32 27 0x80b6b0846084806484734031431064ba84b94086b476a674648074ba64ba84b960b8b476b084a674b062648064ba84b9b097b4766084a674904140316480431084b9b476b276608440316480431084b972b6b476608440316480431060844031431064baa687403143ba84b9a8b7a6b7b497b387b876 box12135_7_gram8_run0_eq (box12135_7_gram8_run32_eq)

def box12135_7_gram8 : Tree 12 := .close 59 0x80b6b0846084806484734031431064ba84b94086b476a674648074ba64ba84b960b8b476b084a674b062648064ba84b9b097b4766084a674904140316480431084b9b476b276608440316480431084b972b6b476608440316480431060844031431064baa687403143ba84b9a8b7a6b7b497b387b876
private theorem box12135_7_gram8_checked : box12135_7_gram8.checkToFrom row12135Orientation.signs (fun _ => false) box12135_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box12135_7_gram8_run (by decide +kernel)

def box12135_7_gram2 : Tree 12 := .split 1 0xb497 7 11 (166268036951524) box12135_7_gram3 box12135_7_gram8
private theorem box12135_7_gram2_checked : box12135_7_gram2.checkToFrom row12135Orientation.signs (fun _ => false) box12135_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12135_7_gram2_run box12135_7_gram2_left_eq box12135_7_gram2_right_eq box12135_7_gram3_checked box12135_7_gram8_checked

def box12135_7_gram0 : Tree 12 := .split 26 0xb76582652130321065b875986497b28696b582b5b86595b865b89586b28696b5b86565b89586928696b5b385b865917465824031 7 11 (125792703509073) box12135_7_gram1 box12135_7_gram2
private theorem box12135_7_gram0_checked : box12135_7_gram0.checkToFrom row12135Orientation.signs (fun _ => false) box12135_7_start = true :=
  Tree.checkToFrom_split_eq box12135_7_gram0_run box12135_7_gram0_left_eq box12135_7_gram0_right_eq box12135_7_gram1_checked box12135_7_gram2_checked

def box12135_7 : CoherenceTree 12 := .box box12135_7_gram0

theorem box12135_7_checked : box12135_7.withAngles row12135Pattern row12135Orientation.signs row12135Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12135Pattern) (s := row12135Orientation.signs) (cuts := row12135Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12135_7_gram0)
    box12135_7_start_eq box12135_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
