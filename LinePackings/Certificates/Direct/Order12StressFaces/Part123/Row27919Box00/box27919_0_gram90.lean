module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box00.Bounds

/-! # Gram checks for row 27919 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27919_0_gram90_run : box27919_0_gram24_right.bind (run row27919Orientation.signs 0 0x0) = box27919_0_gram24_right :=
  run_from_zero row27919Orientation.signs 0 box27919_0_gram24_right

private def box27919_0_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram24_right 0 0 1 7 (-61246738316794) false).map Grid.toRows)
private def box27919_0_gram90_left : Option (Grid 12) := box27919_0_gram90_leftRows.map Grid.ofRows
private theorem box27919_0_gram90_left_eq : splitChild? row27919Orientation.signs box27919_0_gram24_right 0 0 1 7 (-61246738316794) false = box27919_0_gram90_left := by decide +kernel

private def box27919_0_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram24_right 0 0 1 7 (-61246738316794) true).map Grid.toRows)
private def box27919_0_gram90_right : Option (Grid 12) := box27919_0_gram90_rightRows.map Grid.ofRows
private theorem box27919_0_gram90_right_eq : splitChild? row27919Orientation.signs box27919_0_gram24_right 0 0 1 7 (-61246738316794) true = box27919_0_gram90_right := by decide +kernel

private def box27919_0_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram90_left.bind (run row27919Orientation.signs 21 0x321098752130321097832130321098752130321097839853975373212130321082718541213054713271))).map Grid.toRows)
private def box27919_0_gram91_run0 : Option (Grid 12) := box27919_0_gram91_run0Rows.map Grid.ofRows
private theorem box27919_0_gram91_run0_eq : (box27919_0_gram90_left.bind (run row27919Orientation.signs 21 0x321098752130321097832130321098752130321097839853975373212130321082718541213054713271)) = box27919_0_gram91_run0 := by decide +kernel

private theorem box27919_0_gram91_run : box27919_0_gram90_left.bind (run row27919Orientation.signs 21 0x321098752130321097832130321098752130321097839853975373212130321082718541213054713271) = box27919_0_gram91_run0 :=
  box27919_0_gram91_run0_eq

private def box27919_0_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram91_run0 0 0 3 7 (134868235435683) false).map Grid.toRows)
private def box27919_0_gram91_left : Option (Grid 12) := box27919_0_gram91_leftRows.map Grid.ofRows
private theorem box27919_0_gram91_left_eq : splitChild? row27919Orientation.signs box27919_0_gram91_run0 0 0 3 7 (134868235435683) false = box27919_0_gram91_left := by decide +kernel

private def box27919_0_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram91_run0 0 0 3 7 (134868235435683) true).map Grid.toRows)
private def box27919_0_gram91_right : Option (Grid 12) := box27919_0_gram91_rightRows.map Grid.ofRows
private theorem box27919_0_gram91_right_eq : splitChild? row27919Orientation.signs box27919_0_gram91_run0 0 0 3 7 (134868235435683) true = box27919_0_gram91_right := by decide +kernel

private def box27919_0_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram91_left.bind (run row27919Orientation.signs 26 0x20767683708363826082637280627632637176316021618261528193917365829152632060848593978392839873827380737031))).map Grid.toRows)
private def box27919_0_gram92_run0 : Option (Grid 12) := box27919_0_gram92_run0Rows.map Grid.ofRows
private theorem box27919_0_gram92_run0_eq : (box27919_0_gram91_left.bind (run row27919Orientation.signs 26 0x20767683708363826082637280627632637176316021618261528193917365829152632060848593978392839873827380737031)) = box27919_0_gram92_run0 := by decide +kernel

private theorem box27919_0_gram92_run : box27919_0_gram91_left.bind (run row27919Orientation.signs 26 0x20767683708363826082637280627632637176316021618261528193917365829152632060848593978392839873827380737031) = box27919_0_gram92_run0 :=
  box27919_0_gram92_run0_eq

def box27919_0_gram92 : Tree 12 := .close 26 0x20767683708363826082637280627632637176316021618261528193917365829152632060848593978392839873827380737031
private theorem box27919_0_gram92_checked : box27919_0_gram92.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram91_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram92_run (by decide +kernel)

private def box27919_0_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram91_right.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_0_gram93_run0 : Option (Grid 12) := box27919_0_gram93_run0Rows.map Grid.ofRows
private theorem box27919_0_gram93_run0_eq : (box27919_0_gram91_right.bind (run row27919Orientation.signs 1 0x3271)) = box27919_0_gram93_run0 := by decide +kernel

private theorem box27919_0_gram93_run : box27919_0_gram91_right.bind (run row27919Orientation.signs 1 0x3271) = box27919_0_gram93_run0 :=
  box27919_0_gram93_run0_eq

def box27919_0_gram93 : Tree 12 := .close 1 0x3271
private theorem box27919_0_gram93_checked : box27919_0_gram93.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram91_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram93_run (by decide +kernel)

def box27919_0_gram91 : Tree 12 := .split 21 0x321098752130321097832130321098752130321097839853975373212130321082718541213054713271 3 7 (134868235435683) box27919_0_gram92 box27919_0_gram93
private theorem box27919_0_gram91_checked : box27919_0_gram91.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram90_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram91_run box27919_0_gram91_left_eq box27919_0_gram91_right_eq box27919_0_gram92_checked box27919_0_gram93_checked

private def box27919_0_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram90_right.bind (run row27919Orientation.signs 32 0x82708260705470834083804360828062608143718271618460847154804350436182437182712130321061756582857154718271327140517321435021303210715454713271502121303210715480735043738154714371327170515021213071545043547143713271854171545471))).map Grid.toRows)
private def box27919_0_gram94_run0 : Option (Grid 12) := box27919_0_gram94_run0Rows.map Grid.ofRows
private theorem box27919_0_gram94_run0_eq : (box27919_0_gram90_right.bind (run row27919Orientation.signs 32 0x82708260705470834083804360828062608143718271618460847154804350436182437182712130321061756582857154718271327140517321435021303210715454713271502121303210715480735043738154714371327170515021213071545043547143713271854171545471)) = box27919_0_gram94_run0 := by decide +kernel

private def box27919_0_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram94_run0.bind (run row27919Orientation.signs 24 0x827082607054708340838043608280626081437182716184608471548043504361824371827121303210617565828571))).map Grid.toRows)
private def box27919_0_gram94_run32 : Option (Grid 12) := box27919_0_gram94_run32Rows.map Grid.ofRows
private theorem box27919_0_gram94_run32_eq : (box27919_0_gram94_run0.bind (run row27919Orientation.signs 24 0x827082607054708340838043608280626081437182716184608471548043504361824371827121303210617565828571)) = box27919_0_gram94_run32 := by decide +kernel

private theorem box27919_0_gram94_run : box27919_0_gram90_right.bind (run row27919Orientation.signs 56 0x82708260705470834083804360828062608143718271618460847154804350436182437182712130321061756582857154718271327140517321435021303210715454713271502121303210715480735043738154714371327170515021213071545043547143713271854171545471) = box27919_0_gram94_run32 :=
  run_from_eq row27919Orientation.signs 32 24 0x82708260705470834083804360828062608143718271618460847154804350436182437182712130321061756582857154718271327140517321435021303210715454713271502121303210715480735043738154714371327170515021213071545043547143713271854171545471 box27919_0_gram94_run0_eq (box27919_0_gram94_run32_eq)

def box27919_0_gram94 : Tree 12 := .close 56 0x82708260705470834083804360828062608143718271618460847154804350436182437182712130321061756582857154718271327140517321435021303210715454713271502121303210715480735043738154714371327170515021213071545043547143713271854171545471
private theorem box27919_0_gram94_checked : box27919_0_gram94.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram90_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram94_run (by decide +kernel)

def box27919_0_gram90 : Tree 12 := .split 0 0x0 1 7 (-61246738316794) box27919_0_gram91 box27919_0_gram94
theorem box27919_0_gram90_checked : box27919_0_gram90.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram90_run box27919_0_gram90_left_eq box27919_0_gram90_right_eq box27919_0_gram91_checked box27919_0_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
