module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.Bounds

/-! # Gram checks for row 27919 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_8_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram20_right.bind (run row27919Orientation.signs 8 0x32102130321021303210213032759753))).map Grid.toRows)
private def box27919_8_gram144_run0 : Option (Grid 12) := box27919_8_gram144_run0Rows.map Grid.ofRows
private theorem box27919_8_gram144_run0_eq : (box27919_8_gram20_right.bind (run row27919Orientation.signs 8 0x32102130321021303210213032759753)) = box27919_8_gram144_run0 := by decide +kernel

private theorem box27919_8_gram144_run : box27919_8_gram20_right.bind (run row27919Orientation.signs 8 0x32102130321021303210213032759753) = box27919_8_gram144_run0 :=
  box27919_8_gram144_run0_eq

private def box27919_8_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram144_run0 0 0 1 7 (-68451477373796) false).map Grid.toRows)
private def box27919_8_gram144_left : Option (Grid 12) := box27919_8_gram144_leftRows.map Grid.ofRows
private theorem box27919_8_gram144_left_eq : splitChild? row27919Orientation.signs box27919_8_gram144_run0 0 0 1 7 (-68451477373796) false = box27919_8_gram144_left := by decide +kernel

private def box27919_8_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram144_run0 0 0 1 7 (-68451477373796) true).map Grid.toRows)
private def box27919_8_gram144_right : Option (Grid 12) := box27919_8_gram144_rightRows.map Grid.ofRows
private theorem box27919_8_gram144_right_eq : splitChild? row27919Orientation.signs box27919_8_gram144_run0 0 0 1 7 (-68451477373796) true = box27919_8_gram144_right := by decide +kernel

private def box27919_8_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram144_left.bind (run row27919Orientation.signs 19 0x8062605280325032527132108273527371327321532121303210213032102173738182713271))).map Grid.toRows)
private def box27919_8_gram145_run0 : Option (Grid 12) := box27919_8_gram145_run0Rows.map Grid.ofRows
private theorem box27919_8_gram145_run0_eq : (box27919_8_gram144_left.bind (run row27919Orientation.signs 19 0x8062605280325032527132108273527371327321532121303210213032102173738182713271)) = box27919_8_gram145_run0 := by decide +kernel

private theorem box27919_8_gram145_run : box27919_8_gram144_left.bind (run row27919Orientation.signs 19 0x8062605280325032527132108273527371327321532121303210213032102173738182713271) = box27919_8_gram145_run0 :=
  box27919_8_gram145_run0_eq

def box27919_8_gram145 : Tree 12 := .close 19 0x8062605280325032527132108273527371327321532121303210213032102173738182713271
private theorem box27919_8_gram145_checked : box27919_8_gram145.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram144_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram145_run (by decide +kernel)

private def box27919_8_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram144_right.bind (run row27919Orientation.signs 32 0x80738062605280327032827152717031732121303210715481939873917350436582857154714371827152713271732143502130321091757154978354713271732150212130987571549783985354713271854171545471))).map Grid.toRows)
private def box27919_8_gram146_run0 : Option (Grid 12) := box27919_8_gram146_run0Rows.map Grid.ofRows
private theorem box27919_8_gram146_run0_eq : (box27919_8_gram144_right.bind (run row27919Orientation.signs 32 0x80738062605280327032827152717031732121303210715481939873917350436582857154714371827152713271732143502130321091757154978354713271732150212130987571549783985354713271854171545471)) = box27919_8_gram146_run0 := by decide +kernel

private def box27919_8_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram146_run0.bind (run row27919Orientation.signs 12 0x807380626052803270328271527170317321213032107154))).map Grid.toRows)
private def box27919_8_gram146_run32 : Option (Grid 12) := box27919_8_gram146_run32Rows.map Grid.ofRows
private theorem box27919_8_gram146_run32_eq : (box27919_8_gram146_run0.bind (run row27919Orientation.signs 12 0x807380626052803270328271527170317321213032107154)) = box27919_8_gram146_run32 := by decide +kernel

private theorem box27919_8_gram146_run : box27919_8_gram144_right.bind (run row27919Orientation.signs 44 0x80738062605280327032827152717031732121303210715481939873917350436582857154714371827152713271732143502130321091757154978354713271732150212130987571549783985354713271854171545471) = box27919_8_gram146_run32 :=
  run_from_eq row27919Orientation.signs 32 12 0x80738062605280327032827152717031732121303210715481939873917350436582857154714371827152713271732143502130321091757154978354713271732150212130987571549783985354713271854171545471 box27919_8_gram146_run0_eq (box27919_8_gram146_run32_eq)

def box27919_8_gram146 : Tree 12 := .close 44 0x80738062605280327032827152717031732121303210715481939873917350436582857154714371827152713271732143502130321091757154978354713271732150212130987571549783985354713271854171545471
private theorem box27919_8_gram146_checked : box27919_8_gram146.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram144_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram146_run (by decide +kernel)

def box27919_8_gram144 : Tree 12 := .split 8 0x32102130321021303210213032759753 1 7 (-68451477373796) box27919_8_gram145 box27919_8_gram146
theorem box27919_8_gram144_checked : box27919_8_gram144.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram144_run box27919_8_gram144_left_eq box27919_8_gram144_right_eq box27919_8_gram145_checked box27919_8_gram146_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
