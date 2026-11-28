module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.Bounds

/-! # Gram checks for row 27658 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_10_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram153_left.bind (run row27658Orientation.signs 3 0x435054715071))).map Grid.toRows)
private def box27658_10_gram154_run0 : Option (Grid 12) := box27658_10_gram154_run0Rows.map Grid.ofRows
private theorem box27658_10_gram154_run0_eq : (box27658_10_gram153_left.bind (run row27658Orientation.signs 3 0x435054715071)) = box27658_10_gram154_run0 := by decide +kernel

private theorem box27658_10_gram154_run : box27658_10_gram153_left.bind (run row27658Orientation.signs 3 0x435054715071) = box27658_10_gram154_run0 :=
  box27658_10_gram154_run0_eq

private def box27658_10_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram154_run0 0 0 0 7 (124583132639764) false).map Grid.toRows)
private def box27658_10_gram154_left : Option (Grid 12) := box27658_10_gram154_leftRows.map Grid.ofRows
private theorem box27658_10_gram154_left_eq : splitChild? row27658Orientation.signs box27658_10_gram154_run0 0 0 0 7 (124583132639764) false = box27658_10_gram154_left := by decide +kernel

private def box27658_10_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram154_run0 0 0 0 7 (124583132639764) true).map Grid.toRows)
private def box27658_10_gram154_right : Option (Grid 12) := box27658_10_gram154_rightRows.map Grid.ofRows
private theorem box27658_10_gram154_right_eq : splitChild? row27658Orientation.signs box27658_10_gram154_run0 0 0 0 7 (124583132639764) true = box27658_10_gram154_right := by decide +kernel

private def box27658_10_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram154_left.bind (run row27658Orientation.signs 7 0x9540403186727632437132707310))).map Grid.toRows)
private def box27658_10_gram155_run0 : Option (Grid 12) := box27658_10_gram155_run0Rows.map Grid.ofRows
private theorem box27658_10_gram155_run0_eq : (box27658_10_gram154_left.bind (run row27658Orientation.signs 7 0x9540403186727632437132707310)) = box27658_10_gram155_run0 := by decide +kernel

private theorem box27658_10_gram155_run : box27658_10_gram154_left.bind (run row27658Orientation.signs 7 0x9540403186727632437132707310) = box27658_10_gram155_run0 :=
  box27658_10_gram155_run0_eq

private def box27658_10_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram155_run0 0 0 1 7 (-86472497630364) false).map Grid.toRows)
private def box27658_10_gram155_left : Option (Grid 12) := box27658_10_gram155_leftRows.map Grid.ofRows
private theorem box27658_10_gram155_left_eq : splitChild? row27658Orientation.signs box27658_10_gram155_run0 0 0 1 7 (-86472497630364) false = box27658_10_gram155_left := by decide +kernel

private def box27658_10_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram155_run0 0 0 1 7 (-86472497630364) true).map Grid.toRows)
private def box27658_10_gram155_right : Option (Grid 12) := box27658_10_gram155_rightRows.map Grid.ofRows
private theorem box27658_10_gram155_right_eq : splitChild? row27658Orientation.signs box27658_10_gram155_run0 0 0 1 7 (-86472497630364) true = box27658_10_gram155_right := by decide +kernel

private def box27658_10_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram155_left.bind (run row27658Orientation.signs 32 0xb186b176b6a586756175b593b740954065ba86b9b6a5b695b593b193b0836573985390538671534140318621984095409140b384617321739053914376328571547153714371827180715071407132707310))).map Grid.toRows)
private def box27658_10_gram156_run0 : Option (Grid 12) := box27658_10_gram156_run0Rows.map Grid.ofRows
private theorem box27658_10_gram156_run0_eq : (box27658_10_gram155_left.bind (run row27658Orientation.signs 32 0xb186b176b6a586756175b593b740954065ba86b9b6a5b695b593b193b0836573985390538671534140318621984095409140b384617321739053914376328571547153714371827180715071407132707310)) = box27658_10_gram156_run0 := by decide +kernel

private def box27658_10_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram156_run0.bind (run row27658Orientation.signs 9 0xb186b176b6a586756175b593b740954065ba))).map Grid.toRows)
private def box27658_10_gram156_run32 : Option (Grid 12) := box27658_10_gram156_run32Rows.map Grid.ofRows
private theorem box27658_10_gram156_run32_eq : (box27658_10_gram156_run0.bind (run row27658Orientation.signs 9 0xb186b176b6a586756175b593b740954065ba)) = box27658_10_gram156_run32 := by decide +kernel

private theorem box27658_10_gram156_run : box27658_10_gram155_left.bind (run row27658Orientation.signs 41 0xb186b176b6a586756175b593b740954065ba86b9b6a5b695b593b193b0836573985390538671534140318621984095409140b384617321739053914376328571547153714371827180715071407132707310) = box27658_10_gram156_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0xb186b176b6a586756175b593b740954065ba86b9b6a5b695b593b193b0836573985390538671534140318621984095409140b384617321739053914376328571547153714371827180715071407132707310 box27658_10_gram156_run0_eq (box27658_10_gram156_run32_eq)

def box27658_10_gram156 : Tree 12 := .close 41 0xb186b176b6a586756175b593b740954065ba86b9b6a5b695b593b193b0836573985390538671534140318621984095409140b384617321739053914376328571547153714371827180715071407132707310
private theorem box27658_10_gram156_checked : box27658_10_gram156.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram155_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram156_run (by decide +kernel)

private def box27658_10_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram155_right.bind (run row27658Orientation.signs 16 0xb5939540914092539053954090535031b083534140319540b384547143715071))).map Grid.toRows)
private def box27658_10_gram157_run0 : Option (Grid 12) := box27658_10_gram157_run0Rows.map Grid.ofRows
private theorem box27658_10_gram157_run0_eq : (box27658_10_gram155_right.bind (run row27658Orientation.signs 16 0xb5939540914092539053954090535031b083534140319540b384547143715071)) = box27658_10_gram157_run0 := by decide +kernel

private theorem box27658_10_gram157_run : box27658_10_gram155_right.bind (run row27658Orientation.signs 16 0xb5939540914092539053954090535031b083534140319540b384547143715071) = box27658_10_gram157_run0 :=
  box27658_10_gram157_run0_eq

private def box27658_10_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram157_run0 0 0 0 7 (119053292481493) false).map Grid.toRows)
private def box27658_10_gram157_left : Option (Grid 12) := box27658_10_gram157_leftRows.map Grid.ofRows
private theorem box27658_10_gram157_left_eq : splitChild? row27658Orientation.signs box27658_10_gram157_run0 0 0 0 7 (119053292481493) false = box27658_10_gram157_left := by decide +kernel

private def box27658_10_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram157_run0 0 0 0 7 (119053292481493) true).map Grid.toRows)
private def box27658_10_gram157_right : Option (Grid 12) := box27658_10_gram157_rightRows.map Grid.ofRows
private theorem box27658_10_gram157_right_eq : splitChild? row27658Orientation.signs box27658_10_gram157_run0 0 0 0 7 (119053292481493) true = box27658_10_gram157_right := by decide +kernel

private def box27658_10_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram157_left.bind (run row27658Orientation.signs 9 0x527353414031617376324371327097407310))).map Grid.toRows)
private def box27658_10_gram158_run0 : Option (Grid 12) := box27658_10_gram158_run0Rows.map Grid.ofRows
private theorem box27658_10_gram158_run0_eq : (box27658_10_gram157_left.bind (run row27658Orientation.signs 9 0x527353414031617376324371327097407310)) = box27658_10_gram158_run0 := by decide +kernel

private theorem box27658_10_gram158_run : box27658_10_gram157_left.bind (run row27658Orientation.signs 9 0x527353414031617376324371327097407310) = box27658_10_gram158_run0 :=
  box27658_10_gram158_run0_eq

private def box27658_10_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram158_run0 0 0 1 7 (-83674656509159) false).map Grid.toRows)
private def box27658_10_gram158_left : Option (Grid 12) := box27658_10_gram158_leftRows.map Grid.ofRows
private theorem box27658_10_gram158_left_eq : splitChild? row27658Orientation.signs box27658_10_gram158_run0 0 0 1 7 (-83674656509159) false = box27658_10_gram158_left := by decide +kernel

private def box27658_10_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram158_run0 0 0 1 7 (-83674656509159) true).map Grid.toRows)
private def box27658_10_gram158_right : Option (Grid 12) := box27658_10_gram158_rightRows.map Grid.ofRows
private theorem box27658_10_gram158_right_eq : splitChild? row27658Orientation.signs box27658_10_gram158_run0 0 0 1 7 (-83674656509159) true = box27658_10_gram158_right := by decide +kernel

private def box27658_10_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram158_left.bind (run row27658Orientation.signs 23 0x536265bab5a6b6a5b695b593527365325341954065bab695b3846573527390537632547143715071407132707310))).map Grid.toRows)
private def box27658_10_gram159_run0 : Option (Grid 12) := box27658_10_gram159_run0Rows.map Grid.ofRows
private theorem box27658_10_gram159_run0_eq : (box27658_10_gram158_left.bind (run row27658Orientation.signs 23 0x536265bab5a6b6a5b695b593527365325341954065bab695b3846573527390537632547143715071407132707310)) = box27658_10_gram159_run0 := by decide +kernel

private theorem box27658_10_gram159_run : box27658_10_gram158_left.bind (run row27658Orientation.signs 23 0x536265bab5a6b6a5b695b593527365325341954065bab695b3846573527390537632547143715071407132707310) = box27658_10_gram159_run0 :=
  box27658_10_gram159_run0_eq

def box27658_10_gram159 : Tree 12 := .close 23 0x536265bab5a6b6a5b695b593527365325341954065bab695b3846573527390537632547143715071407132707310
private theorem box27658_10_gram159_checked : box27658_10_gram159.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram158_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram159_run (by decide +kernel)

private def box27658_10_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram158_right.bind (run row27658Orientation.signs 32 0xb186b1768176b6a5617586b4b684b593b193765386b1b781b681867164716451954065ba86b9b176b6a5b69561759174b593b1939853905365326132b7815031b79098709740954065bab69591742174b593b193b083527390536532534150414031427097409540b384b1849174905385718471547143715071407142312170))).map Grid.toRows)
private def box27658_10_gram160_run0 : Option (Grid 12) := box27658_10_gram160_run0Rows.map Grid.ofRows
private theorem box27658_10_gram160_run0_eq : (box27658_10_gram158_right.bind (run row27658Orientation.signs 32 0xb186b1768176b6a5617586b4b684b593b193765386b1b781b681867164716451954065ba86b9b176b6a5b69561759174b593b1939853905365326132b7815031b79098709740954065bab69591742174b593b193b083527390536532534150414031427097409540b384b1849174905385718471547143715071407142312170)) = box27658_10_gram160_run0 := by decide +kernel

private def box27658_10_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram160_run0.bind (run row27658Orientation.signs 32 0xb186b1768176b6a5617586b4b684b593b193765386b1b781b681867164716451954065ba86b9b176b6a5b69561759174b593b1939853905365326132b7815031))).map Grid.toRows)
private def box27658_10_gram160_run32 : Option (Grid 12) := box27658_10_gram160_run32Rows.map Grid.ofRows
private theorem box27658_10_gram160_run32_eq : (box27658_10_gram160_run0.bind (run row27658Orientation.signs 32 0xb186b1768176b6a5617586b4b684b593b193765386b1b781b681867164716451954065ba86b9b176b6a5b69561759174b593b1939853905365326132b7815031)) = box27658_10_gram160_run32 := by decide +kernel

private theorem box27658_10_gram160_run : box27658_10_gram158_right.bind (run row27658Orientation.signs 64 0xb186b1768176b6a5617586b4b684b593b193765386b1b781b681867164716451954065ba86b9b176b6a5b69561759174b593b1939853905365326132b7815031b79098709740954065bab69591742174b593b193b083527390536532534150414031427097409540b384b1849174905385718471547143715071407142312170) = box27658_10_gram160_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0xb186b1768176b6a5617586b4b684b593b193765386b1b781b681867164716451954065ba86b9b176b6a5b69561759174b593b1939853905365326132b7815031b79098709740954065bab69591742174b593b193b083527390536532534150414031427097409540b384b1849174905385718471547143715071407142312170 box27658_10_gram160_run0_eq (box27658_10_gram160_run32_eq)

def box27658_10_gram160 : Tree 12 := .close 64 0xb186b1768176b6a5617586b4b684b593b193765386b1b781b681867164716451954065ba86b9b176b6a5b69561759174b593b1939853905365326132b7815031b79098709740954065bab69591742174b593b193b083527390536532534150414031427097409540b384b1849174905385718471547143715071407142312170
private theorem box27658_10_gram160_checked : box27658_10_gram160.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram158_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram160_run (by decide +kernel)

def box27658_10_gram158 : Tree 12 := .split 9 0x527353414031617376324371327097407310 1 7 (-83674656509159) box27658_10_gram159 box27658_10_gram160
private theorem box27658_10_gram158_checked : box27658_10_gram158.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram157_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram158_run box27658_10_gram158_left_eq box27658_10_gram158_right_eq box27658_10_gram159_checked box27658_10_gram160_checked

private def box27658_10_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram157_right.bind (run row27658Orientation.signs 32 0x7321321021b8b176b6a5b2a56175a265b593b19352736532b7815341b790827097409540914065bab695b384b19365735273617321738073905391437632437150714071b290327021707310))).map Grid.toRows)
private def box27658_10_gram161_run0 : Option (Grid 12) := box27658_10_gram161_run0Rows.map Grid.ofRows
private theorem box27658_10_gram161_run0_eq : (box27658_10_gram157_right.bind (run row27658Orientation.signs 32 0x7321321021b8b176b6a5b2a56175a265b593b19352736532b7815341b790827097409540914065bab695b384b19365735273617321738073905391437632437150714071b290327021707310)) = box27658_10_gram161_run0 := by decide +kernel

private def box27658_10_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram161_run0.bind (run row27658Orientation.signs 6 0x7321321021b8b176b6a5b2a5))).map Grid.toRows)
private def box27658_10_gram161_run32 : Option (Grid 12) := box27658_10_gram161_run32Rows.map Grid.ofRows
private theorem box27658_10_gram161_run32_eq : (box27658_10_gram161_run0.bind (run row27658Orientation.signs 6 0x7321321021b8b176b6a5b2a5)) = box27658_10_gram161_run32 := by decide +kernel

private theorem box27658_10_gram161_run : box27658_10_gram157_right.bind (run row27658Orientation.signs 38 0x7321321021b8b176b6a5b2a56175a265b593b19352736532b7815341b790827097409540914065bab695b384b19365735273617321738073905391437632437150714071b290327021707310) = box27658_10_gram161_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0x7321321021b8b176b6a5b2a56175a265b593b19352736532b7815341b790827097409540914065bab695b384b19365735273617321738073905391437632437150714071b290327021707310 box27658_10_gram161_run0_eq (box27658_10_gram161_run32_eq)

def box27658_10_gram161 : Tree 12 := .close 38 0x7321321021b8b176b6a5b2a56175a265b593b19352736532b7815341b790827097409540914065bab695b384b19365735273617321738073905391437632437150714071b290327021707310
private theorem box27658_10_gram161_checked : box27658_10_gram161.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram157_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram161_run (by decide +kernel)

def box27658_10_gram157 : Tree 12 := .split 16 0xb5939540914092539053954090535031b083534140319540b384547143715071 0 7 (119053292481493) box27658_10_gram158 box27658_10_gram161
private theorem box27658_10_gram157_checked : box27658_10_gram157.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram155_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram157_run box27658_10_gram157_left_eq box27658_10_gram157_right_eq box27658_10_gram158_checked box27658_10_gram161_checked

def box27658_10_gram155 : Tree 12 := .split 7 0x9540403186727632437132707310 1 7 (-86472497630364) box27658_10_gram156 box27658_10_gram157
private theorem box27658_10_gram155_checked : box27658_10_gram155.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram154_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram155_run box27658_10_gram155_left_eq box27658_10_gram155_right_eq box27658_10_gram156_checked box27658_10_gram157_checked

private def box27658_10_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram154_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_10_gram162_run0 : Option (Grid 12) := box27658_10_gram162_run0Rows.map Grid.ofRows
private theorem box27658_10_gram162_run0_eq : (box27658_10_gram154_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_10_gram162_run0 := by decide +kernel

private theorem box27658_10_gram162_run : box27658_10_gram154_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_10_gram162_run0 :=
  box27658_10_gram162_run0_eq

def box27658_10_gram162 : Tree 12 := .close 1 0x7210
private theorem box27658_10_gram162_checked : box27658_10_gram162.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram154_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram162_run (by decide +kernel)

def box27658_10_gram154 : Tree 12 := .split 3 0x435054715071 0 7 (124583132639764) box27658_10_gram155 box27658_10_gram162
theorem box27658_10_gram154_checked : box27658_10_gram154.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram153_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram154_run box27658_10_gram154_left_eq box27658_10_gram154_right_eq box27658_10_gram155_checked box27658_10_gram162_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
