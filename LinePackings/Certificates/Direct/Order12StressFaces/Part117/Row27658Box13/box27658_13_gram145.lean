module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.Bounds

/-! # Gram checks for row 27658 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram137_right.bind (run row27658Orientation.signs 2 0x32707310))).map Grid.toRows)
private def box27658_13_gram145_run0 : Option (Grid 12) := box27658_13_gram145_run0Rows.map Grid.ofRows
private theorem box27658_13_gram145_run0_eq : (box27658_13_gram137_right.bind (run row27658Orientation.signs 2 0x32707310)) = box27658_13_gram145_run0 := by decide +kernel

private theorem box27658_13_gram145_run : box27658_13_gram137_right.bind (run row27658Orientation.signs 2 0x32707310) = box27658_13_gram145_run0 :=
  box27658_13_gram145_run0_eq

private def box27658_13_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram145_run0 0 0 1 7 (-87857717546406) false).map Grid.toRows)
private def box27658_13_gram145_left : Option (Grid 12) := box27658_13_gram145_leftRows.map Grid.ofRows
private theorem box27658_13_gram145_left_eq : splitChild? row27658Orientation.signs box27658_13_gram145_run0 0 0 1 7 (-87857717546406) false = box27658_13_gram145_left := by decide +kernel

private def box27658_13_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram145_run0 0 0 1 7 (-87857717546406) true).map Grid.toRows)
private def box27658_13_gram145_right : Option (Grid 12) := box27658_13_gram145_rightRows.map Grid.ofRows
private theorem box27658_13_gram145_right_eq : splitChild? row27658Orientation.signs box27658_13_gram145_run0 0 0 1 7 (-87857717546406) true = box27658_13_gram145_right := by decide +kernel

private def box27658_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram145_left.bind (run row27658Orientation.signs 18 0x9540925390539540b0835341504142314031b38421738653547143718071507132707310))).map Grid.toRows)
private def box27658_13_gram146_run0 : Option (Grid 12) := box27658_13_gram146_run0Rows.map Grid.ofRows
private theorem box27658_13_gram146_run0_eq : (box27658_13_gram145_left.bind (run row27658Orientation.signs 18 0x9540925390539540b0835341504142314031b38421738653547143718071507132707310)) = box27658_13_gram146_run0 := by decide +kernel

private theorem box27658_13_gram146_run : box27658_13_gram145_left.bind (run row27658Orientation.signs 18 0x9540925390539540b0835341504142314031b38421738653547143718071507132707310) = box27658_13_gram146_run0 :=
  box27658_13_gram146_run0_eq

private def box27658_13_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram146_run0 0 0 0 7 (108425094046128) false).map Grid.toRows)
private def box27658_13_gram146_left : Option (Grid 12) := box27658_13_gram146_leftRows.map Grid.ofRows
private theorem box27658_13_gram146_left_eq : splitChild? row27658Orientation.signs box27658_13_gram146_run0 0 0 0 7 (108425094046128) false = box27658_13_gram146_left := by decide +kernel

private def box27658_13_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram146_run0 0 0 0 7 (108425094046128) true).map Grid.toRows)
private def box27658_13_gram146_right : Option (Grid 12) := box27658_13_gram146_rightRows.map Grid.ofRows
private theorem box27658_13_gram146_right_eq : splitChild? row27658Orientation.signs box27658_13_gram146_run0 0 0 0 7 (108425094046128) true = box27658_13_gram146_right := by decide +kernel

private def box27658_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram146_left.bind (run row27658Orientation.signs 5 0x534140314371b2907310))).map Grid.toRows)
private def box27658_13_gram147_run0 : Option (Grid 12) := box27658_13_gram147_run0Rows.map Grid.ofRows
private theorem box27658_13_gram147_run0_eq : (box27658_13_gram146_left.bind (run row27658Orientation.signs 5 0x534140314371b2907310)) = box27658_13_gram147_run0 := by decide +kernel

private theorem box27658_13_gram147_run : box27658_13_gram146_left.bind (run row27658Orientation.signs 5 0x534140314371b2907310) = box27658_13_gram147_run0 :=
  box27658_13_gram147_run0_eq

private def box27658_13_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram147_run0 0 0 1 7 (-90592964157501) false).map Grid.toRows)
private def box27658_13_gram147_left : Option (Grid 12) := box27658_13_gram147_leftRows.map Grid.ofRows
private theorem box27658_13_gram147_left_eq : splitChild? row27658Orientation.signs box27658_13_gram147_run0 0 0 1 7 (-90592964157501) false = box27658_13_gram147_left := by decide +kernel

private def box27658_13_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram147_run0 0 0 1 7 (-90592964157501) true).map Grid.toRows)
private def box27658_13_gram147_right : Option (Grid 12) := box27658_13_gram147_rightRows.map Grid.ofRows
private theorem box27658_13_gram147_right_eq : splitChild? row27658Orientation.signs box27658_13_gram147_run0 0 0 1 7 (-90592964157501) true = box27658_13_gram147_right := by decide +kernel

private def box27658_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram147_left.bind (run row27658Orientation.signs 32 0x95636352954065bab5a6b6a5b6956395b59390536532954065bab6a5b695b5935273905365325341504140319540b384527350739053547143715071407132707310))).map Grid.toRows)
private def box27658_13_gram148_run0 : Option (Grid 12) := box27658_13_gram148_run0Rows.map Grid.ofRows
private theorem box27658_13_gram148_run0_eq : (box27658_13_gram147_left.bind (run row27658Orientation.signs 32 0x95636352954065bab5a6b6a5b6956395b59390536532954065bab6a5b695b5935273905365325341504140319540b384527350739053547143715071407132707310)) = box27658_13_gram148_run0 := by decide +kernel

private def box27658_13_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram148_run0.bind (run row27658Orientation.signs 1 0x9563))).map Grid.toRows)
private def box27658_13_gram148_run32 : Option (Grid 12) := box27658_13_gram148_run32Rows.map Grid.ofRows
private theorem box27658_13_gram148_run32_eq : (box27658_13_gram148_run0.bind (run row27658Orientation.signs 1 0x9563)) = box27658_13_gram148_run32 := by decide +kernel

private theorem box27658_13_gram148_run : box27658_13_gram147_left.bind (run row27658Orientation.signs 33 0x95636352954065bab5a6b6a5b6956395b59390536532954065bab6a5b695b5935273905365325341504140319540b384527350739053547143715071407132707310) = box27658_13_gram148_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x95636352954065bab5a6b6a5b6956395b59390536532954065bab6a5b695b5935273905365325341504140319540b384527350739053547143715071407132707310 box27658_13_gram148_run0_eq (box27658_13_gram148_run32_eq)

def box27658_13_gram148 : Tree 12 := .close 33 0x95636352954065bab5a6b6a5b6956395b59390536532954065bab6a5b695b5935273905365325341504140319540b384527350739053547143715071407132707310
private theorem box27658_13_gram148_checked : box27658_13_gram148.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram147_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram148_run (by decide +kernel)

private def box27658_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram147_right.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b684b5936593649395626452635286b1b781b621862165ba86b96497b296b6a5b6956395b593b193615265326132b28182715271927021709840b7409740954065bab69591742174b593b193b0836573905350715341504198704270974095409140b384b1845074905376328471547143715071407132707310))).map Grid.toRows)
private def box27658_13_gram149_run0 : Option (Grid 12) := box27658_13_gram149_run0Rows.map Grid.ofRows
private theorem box27658_13_gram149_run0_eq : (box27658_13_gram147_right.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b684b5936593649395626452635286b1b781b621862165ba86b96497b296b6a5b6956395b593b193615265326132b28182715271927021709840b7409740954065bab69591742174b593b193b0836573905350715341504198704270974095409140b384b1845074905376328471547143715071407132707310)) = box27658_13_gram149_run0 := by decide +kernel

private def box27658_13_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram149_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b684b5936593649395626452635286b1b781b621862165ba86b96497b296b6a5b6956395b593b193615265326132b28182715271927021709840))).map Grid.toRows)
private def box27658_13_gram149_run32 : Option (Grid 12) := box27658_13_gram149_run32Rows.map Grid.ofRows
private theorem box27658_13_gram149_run32_eq : (box27658_13_gram149_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b684b5936593649395626452635286b1b781b621862165ba86b96497b296b6a5b6956395b593b193615265326132b28182715271927021709840)) = box27658_13_gram149_run32 := by decide +kernel

private def box27658_13_gram149_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram149_run32.bind (run row27658Orientation.signs 2 0xb186b176))).map Grid.toRows)
private def box27658_13_gram149_run64 : Option (Grid 12) := box27658_13_gram149_run64Rows.map Grid.ofRows
private theorem box27658_13_gram149_run64_eq : (box27658_13_gram149_run32.bind (run row27658Orientation.signs 2 0xb186b176)) = box27658_13_gram149_run64 := by decide +kernel

private theorem box27658_13_gram149_run : box27658_13_gram147_right.bind (run row27658Orientation.signs 66 0xb186b176b6a5617586b4b684b5936593649395626452635286b1b781b621862165ba86b96497b296b6a5b6956395b593b193615265326132b28182715271927021709840b7409740954065bab69591742174b593b193b0836573905350715341504198704270974095409140b384b1845074905376328471547143715071407132707310) = box27658_13_gram149_run64 :=
  run_from_eq row27658Orientation.signs 32 34 0xb186b176b6a5617586b4b684b5936593649395626452635286b1b781b621862165ba86b96497b296b6a5b6956395b593b193615265326132b28182715271927021709840b7409740954065bab69591742174b593b193b0836573905350715341504198704270974095409140b384b1845074905376328471547143715071407132707310 box27658_13_gram149_run0_eq (run_from_eq row27658Orientation.signs 32 2 0xb186b176b6a5617586b4b684b5936593649395626452635286b1b781b621862165ba86b96497b296b6a5b6956395b593b193615265326132b28182715271927021709840 box27658_13_gram149_run32_eq (box27658_13_gram149_run64_eq))

def box27658_13_gram149 : Tree 12 := .close 66 0xb186b176b6a5617586b4b684b5936593649395626452635286b1b781b621862165ba86b96497b296b6a5b6956395b593b193615265326132b28182715271927021709840b7409740954065bab69591742174b593b193b0836573905350715341504198704270974095409140b384b1845074905376328471547143715071407132707310
private theorem box27658_13_gram149_checked : box27658_13_gram149.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram147_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram149_run (by decide +kernel)

def box27658_13_gram147 : Tree 12 := .split 5 0x534140314371b2907310 1 7 (-90592964157501) box27658_13_gram148 box27658_13_gram149
private theorem box27658_13_gram147_checked : box27658_13_gram147.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram146_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram147_run box27658_13_gram147_left_eq box27658_13_gram147_right_eq box27658_13_gram148_checked box27658_13_gram149_checked

private def box27658_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram146_right.bind (run row27658Orientation.signs 32 0xb0a5a065a0b460b4b064b693b59365936493b0839563b5a2a452b3526352a0526052b281a451645165bab5a6b6a5b2a5b6956395a265a165b593b19361529540914065bab6959174b5936573527390535341504142314031827097409540b3846173217350739053a152763243718271807150714071b2904270327021707310))).map Grid.toRows)
private def box27658_13_gram150_run0 : Option (Grid 12) := box27658_13_gram150_run0Rows.map Grid.ofRows
private theorem box27658_13_gram150_run0_eq : (box27658_13_gram146_right.bind (run row27658Orientation.signs 32 0xb0a5a065a0b460b4b064b693b59365936493b0839563b5a2a452b3526352a0526052b281a451645165bab5a6b6a5b2a5b6956395a265a165b593b19361529540914065bab6959174b5936573527390535341504142314031827097409540b3846173217350739053a152763243718271807150714071b2904270327021707310)) = box27658_13_gram150_run0 := by decide +kernel

private def box27658_13_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram150_run0.bind (run row27658Orientation.signs 32 0xb0a5a065a0b460b4b064b693b59365936493b0839563b5a2a452b3526352a0526052b281a451645165bab5a6b6a5b2a5b6956395a265a165b593b19361529540))).map Grid.toRows)
private def box27658_13_gram150_run32 : Option (Grid 12) := box27658_13_gram150_run32Rows.map Grid.ofRows
private theorem box27658_13_gram150_run32_eq : (box27658_13_gram150_run0.bind (run row27658Orientation.signs 32 0xb0a5a065a0b460b4b064b693b59365936493b0839563b5a2a452b3526352a0526052b281a451645165bab5a6b6a5b2a5b6956395a265a165b593b19361529540)) = box27658_13_gram150_run32 := by decide +kernel

private theorem box27658_13_gram150_run : box27658_13_gram146_right.bind (run row27658Orientation.signs 64 0xb0a5a065a0b460b4b064b693b59365936493b0839563b5a2a452b3526352a0526052b281a451645165bab5a6b6a5b2a5b6956395a265a165b593b19361529540914065bab6959174b5936573527390535341504142314031827097409540b3846173217350739053a152763243718271807150714071b2904270327021707310) = box27658_13_gram150_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0xb0a5a065a0b460b4b064b693b59365936493b0839563b5a2a452b3526352a0526052b281a451645165bab5a6b6a5b2a5b6956395a265a165b593b19361529540914065bab6959174b5936573527390535341504142314031827097409540b3846173217350739053a152763243718271807150714071b2904270327021707310 box27658_13_gram150_run0_eq (box27658_13_gram150_run32_eq)

def box27658_13_gram150 : Tree 12 := .close 64 0xb0a5a065a0b460b4b064b693b59365936493b0839563b5a2a452b3526352a0526052b281a451645165bab5a6b6a5b2a5b6956395a265a165b593b19361529540914065bab6959174b5936573527390535341504142314031827097409540b3846173217350739053a152763243718271807150714071b2904270327021707310
private theorem box27658_13_gram150_checked : box27658_13_gram150.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram146_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram150_run (by decide +kernel)

def box27658_13_gram146 : Tree 12 := .split 18 0x9540925390539540b0835341504142314031b38421738653547143718071507132707310 0 7 (108425094046128) box27658_13_gram147 box27658_13_gram150
private theorem box27658_13_gram146_checked : box27658_13_gram146.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram145_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram146_run box27658_13_gram146_left_eq box27658_13_gram146_right_eq box27658_13_gram147_checked box27658_13_gram150_checked

private def box27658_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram145_right.bind (run row27658Orientation.signs 9 0xb193914085414031b3844253847154714371))).map Grid.toRows)
private def box27658_13_gram151_run0 : Option (Grid 12) := box27658_13_gram151_run0Rows.map Grid.ofRows
private theorem box27658_13_gram151_run0_eq : (box27658_13_gram145_right.bind (run row27658Orientation.signs 9 0xb193914085414031b3844253847154714371)) = box27658_13_gram151_run0 := by decide +kernel

private theorem box27658_13_gram151_run : box27658_13_gram145_right.bind (run row27658Orientation.signs 9 0xb193914085414031b3844253847154714371) = box27658_13_gram151_run0 :=
  box27658_13_gram151_run0_eq

private def box27658_13_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram151_run0 0 0 0 7 (108425094046128) false).map Grid.toRows)
private def box27658_13_gram151_left : Option (Grid 12) := box27658_13_gram151_leftRows.map Grid.ofRows
private theorem box27658_13_gram151_left_eq : splitChild? row27658Orientation.signs box27658_13_gram151_run0 0 0 0 7 (108425094046128) false = box27658_13_gram151_left := by decide +kernel

private def box27658_13_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram151_run0 0 0 0 7 (108425094046128) true).map Grid.toRows)
private def box27658_13_gram151_right : Option (Grid 12) := box27658_13_gram151_rightRows.map Grid.ofRows
private theorem box27658_13_gram151_right_eq : splitChild? row27658Orientation.signs box27658_13_gram151_run0 0 0 0 7 (108425094046128) true = box27658_13_gram151_right := by decide +kernel

private def box27658_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram151_left.bind (run row27658Orientation.signs 32 0x65bab2966152b62165bab296b1936152b62165bab2969174b5936152b6219740954065bab296b59390536152b621954065bab296b193b621b2969174b593b193b62192709740b2969174b19392539053b621927097409540b2969174b19392539053974095409174905397409540b695b59390539540b284905365326132b281827152714271507153414270217095402130b3845074b2838673827376324371407132707310))).map Grid.toRows)
private def box27658_13_gram152_run0 : Option (Grid 12) := box27658_13_gram152_run0Rows.map Grid.ofRows
private theorem box27658_13_gram152_run0_eq : (box27658_13_gram151_left.bind (run row27658Orientation.signs 32 0x65bab2966152b62165bab296b1936152b62165bab2969174b5936152b6219740954065bab296b59390536152b621954065bab296b193b621b2969174b593b193b62192709740b2969174b19392539053b621927097409540b2969174b19392539053974095409174905397409540b695b59390539540b284905365326132b281827152714271507153414270217095402130b3845074b2838673827376324371407132707310)) = box27658_13_gram152_run0 := by decide +kernel

private def box27658_13_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram152_run0.bind (run row27658Orientation.signs 32 0x65bab2966152b62165bab296b1936152b62165bab2969174b5936152b6219740954065bab296b59390536152b621954065bab296b193b621b2969174b593b193b62192709740b2969174b19392539053b621927097409540b2969174b1939253905397409540))).map Grid.toRows)
private def box27658_13_gram152_run32 : Option (Grid 12) := box27658_13_gram152_run32Rows.map Grid.ofRows
private theorem box27658_13_gram152_run32_eq : (box27658_13_gram152_run0.bind (run row27658Orientation.signs 32 0x65bab2966152b62165bab296b1936152b62165bab2969174b5936152b6219740954065bab296b59390536152b621954065bab296b193b621b2969174b593b193b62192709740b2969174b19392539053b621927097409540b2969174b1939253905397409540)) = box27658_13_gram152_run32 := by decide +kernel

private def box27658_13_gram152_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram152_run32.bind (run row27658Orientation.signs 19 0x65bab2966152b62165bab296b1936152b62165bab2969174b5936152b6219740954065bab296))).map Grid.toRows)
private def box27658_13_gram152_run64 : Option (Grid 12) := box27658_13_gram152_run64Rows.map Grid.ofRows
private theorem box27658_13_gram152_run64_eq : (box27658_13_gram152_run32.bind (run row27658Orientation.signs 19 0x65bab2966152b62165bab296b1936152b62165bab2969174b5936152b6219740954065bab296)) = box27658_13_gram152_run64 := by decide +kernel

private theorem box27658_13_gram152_run : box27658_13_gram151_left.bind (run row27658Orientation.signs 83 0x65bab2966152b62165bab296b1936152b62165bab2969174b5936152b6219740954065bab296b59390536152b621954065bab296b193b621b2969174b593b193b62192709740b2969174b19392539053b621927097409540b2969174b19392539053974095409174905397409540b695b59390539540b284905365326132b281827152714271507153414270217095402130b3845074b2838673827376324371407132707310) = box27658_13_gram152_run64 :=
  run_from_eq row27658Orientation.signs 32 51 0x65bab2966152b62165bab296b1936152b62165bab2969174b5936152b6219740954065bab296b59390536152b621954065bab296b193b621b2969174b593b193b62192709740b2969174b19392539053b621927097409540b2969174b19392539053974095409174905397409540b695b59390539540b284905365326132b281827152714271507153414270217095402130b3845074b2838673827376324371407132707310 box27658_13_gram152_run0_eq (run_from_eq row27658Orientation.signs 32 19 0x65bab2966152b62165bab296b1936152b62165bab2969174b5936152b6219740954065bab296b59390536152b621954065bab296b193b621b2969174b593b193b62192709740b2969174b19392539053b621927097409540b2969174b1939253905397409540 box27658_13_gram152_run32_eq (box27658_13_gram152_run64_eq))

private def box27658_13_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram152_run64 0 0 1 7 (-85122470935312) false).map Grid.toRows)
private def box27658_13_gram152_left : Option (Grid 12) := box27658_13_gram152_leftRows.map Grid.ofRows
private theorem box27658_13_gram152_left_eq : splitChild? row27658Orientation.signs box27658_13_gram152_run64 0 0 1 7 (-85122470935312) false = box27658_13_gram152_left := by decide +kernel

private def box27658_13_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram152_run64 0 0 1 7 (-85122470935312) true).map Grid.toRows)
private def box27658_13_gram152_right : Option (Grid 12) := box27658_13_gram152_rightRows.map Grid.ofRows
private theorem box27658_13_gram152_right_eq : splitChild? row27658Orientation.signs box27658_13_gram152_run64 0 0 1 7 (-85122470935312) true = box27658_13_gram152_right := by decide +kernel

private def box27658_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram152_left.bind (run row27658Orientation.signs 32 0x9562954065bab5a6b6a5b5939253905365325341b621954065bab296b384b284b184b593b193925390536152613284715471437182715271427150714071b621b321327021707310))).map Grid.toRows)
private def box27658_13_gram153_run0 : Option (Grid 12) := box27658_13_gram153_run0Rows.map Grid.ofRows
private theorem box27658_13_gram153_run0_eq : (box27658_13_gram152_left.bind (run row27658Orientation.signs 32 0x9562954065bab5a6b6a5b5939253905365325341b621954065bab296b384b284b184b593b193925390536152613284715471437182715271427150714071b621b321327021707310)) = box27658_13_gram153_run0 := by decide +kernel

private def box27658_13_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram153_run0.bind (run row27658Orientation.signs 4 0x9562954065bab5a6))).map Grid.toRows)
private def box27658_13_gram153_run32 : Option (Grid 12) := box27658_13_gram153_run32Rows.map Grid.ofRows
private theorem box27658_13_gram153_run32_eq : (box27658_13_gram153_run0.bind (run row27658Orientation.signs 4 0x9562954065bab5a6)) = box27658_13_gram153_run32 := by decide +kernel

private theorem box27658_13_gram153_run : box27658_13_gram152_left.bind (run row27658Orientation.signs 36 0x9562954065bab5a6b6a5b5939253905365325341b621954065bab296b384b284b184b593b193925390536152613284715471437182715271427150714071b621b321327021707310) = box27658_13_gram153_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x9562954065bab5a6b6a5b5939253905365325341b621954065bab296b384b284b184b593b193925390536152613284715471437182715271427150714071b621b321327021707310 box27658_13_gram153_run0_eq (box27658_13_gram153_run32_eq)

def box27658_13_gram153 : Tree 12 := .close 36 0x9562954065bab5a6b6a5b5939253905365325341b621954065bab296b384b284b184b593b193925390536152613284715471437182715271427150714071b621b321327021707310
private theorem box27658_13_gram153_checked : box27658_13_gram153.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram152_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram153_run (by decide +kernel)

private def box27658_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram152_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a59265b5939253653282715341b621b321954065bab296b284b193b6838673827381739253615286327632847154714371827152714271507140718621b321327021707310))).map Grid.toRows)
private def box27658_13_gram154_run0 : Option (Grid 12) := box27658_13_gram154_run0Rows.map Grid.ofRows
private theorem box27658_13_gram154_run0_eq : (box27658_13_gram152_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a59265b5939253653282715341b621b321954065bab296b284b193b6838673827381739253615286327632847154714371827152714271507140718621b321327021707310)) = box27658_13_gram154_run0 := by decide +kernel

private def box27658_13_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram154_run0.bind (run row27658Orientation.signs 5 0x21b8b296b6a59265b593))).map Grid.toRows)
private def box27658_13_gram154_run32 : Option (Grid 12) := box27658_13_gram154_run32Rows.map Grid.ofRows
private theorem box27658_13_gram154_run32_eq : (box27658_13_gram154_run0.bind (run row27658Orientation.signs 5 0x21b8b296b6a59265b593)) = box27658_13_gram154_run32 := by decide +kernel

private theorem box27658_13_gram154_run : box27658_13_gram152_right.bind (run row27658Orientation.signs 37 0x21b8b296b6a59265b5939253653282715341b621b321954065bab296b284b193b6838673827381739253615286327632847154714371827152714271507140718621b321327021707310) = box27658_13_gram154_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0x21b8b296b6a59265b5939253653282715341b621b321954065bab296b284b193b6838673827381739253615286327632847154714371827152714271507140718621b321327021707310 box27658_13_gram154_run0_eq (box27658_13_gram154_run32_eq)

def box27658_13_gram154 : Tree 12 := .close 37 0x21b8b296b6a59265b5939253653282715341b621b321954065bab296b284b193b6838673827381739253615286327632847154714371827152714271507140718621b321327021707310
private theorem box27658_13_gram154_checked : box27658_13_gram154.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram152_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram154_run (by decide +kernel)

def box27658_13_gram152 : Tree 12 := .split 83 0x65bab2966152b62165bab296b1936152b62165bab2969174b5936152b6219740954065bab296b59390536152b621954065bab296b193b621b2969174b593b193b62192709740b2969174b19392539053b621927097409540b2969174b19392539053974095409174905397409540b695b59390539540b284905365326132b281827152714271507153414270217095402130b3845074b2838673827376324371407132707310 1 7 (-85122470935312) box27658_13_gram153 box27658_13_gram154
private theorem box27658_13_gram152_checked : box27658_13_gram152.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram151_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram152_run box27658_13_gram152_left_eq box27658_13_gram152_right_eq box27658_13_gram153_checked box27658_13_gram154_checked

private def box27658_13_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram151_right.bind (run row27658Orientation.signs 14 0xb2909540b08392539053534140319540867376324371507132707310))).map Grid.toRows)
private def box27658_13_gram155_run0 : Option (Grid 12) := box27658_13_gram155_run0Rows.map Grid.ofRows
private theorem box27658_13_gram155_run0_eq : (box27658_13_gram151_right.bind (run row27658Orientation.signs 14 0xb2909540b08392539053534140319540867376324371507132707310)) = box27658_13_gram155_run0 := by decide +kernel

private theorem box27658_13_gram155_run : box27658_13_gram151_right.bind (run row27658Orientation.signs 14 0xb2909540b08392539053534140319540867376324371507132707310) = box27658_13_gram155_run0 :=
  box27658_13_gram155_run0_eq

private def box27658_13_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram155_run0 0 0 1 7 (-85122470935312) false).map Grid.toRows)
private def box27658_13_gram155_left : Option (Grid 12) := box27658_13_gram155_leftRows.map Grid.ofRows
private theorem box27658_13_gram155_left_eq : splitChild? row27658Orientation.signs box27658_13_gram155_run0 0 0 1 7 (-85122470935312) false = box27658_13_gram155_left := by decide +kernel

private def box27658_13_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram155_run0 0 0 1 7 (-85122470935312) true).map Grid.toRows)
private def box27658_13_gram155_right : Option (Grid 12) := box27658_13_gram155_rightRows.map Grid.ofRows
private theorem box27658_13_gram155_right_eq : splitChild? row27658Orientation.signs box27658_13_gram155_run0 0 0 1 7 (-85122470935312) true = box27658_13_gram155_right := by decide +kernel

private def box27658_13_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram155_left.bind (run row27658Orientation.signs 32 0x605360725362765165bab5a663956175b593b6837632653261328671862165ba86b9b6a5b695639561759840954065bab6952174b593985390536532613250314270954065bab695b59365735273905353415041403182709540b3846173507390537632857154714371827180715071327021707310))).map Grid.toRows)
private def box27658_13_gram156_run0 : Option (Grid 12) := box27658_13_gram156_run0Rows.map Grid.ofRows
private theorem box27658_13_gram156_run0_eq : (box27658_13_gram155_left.bind (run row27658Orientation.signs 32 0x605360725362765165bab5a663956175b593b6837632653261328671862165ba86b9b6a5b695639561759840954065bab6952174b593985390536532613250314270954065bab695b59365735273905353415041403182709540b3846173507390537632857154714371827180715071327021707310)) = box27658_13_gram156_run0 := by decide +kernel

private def box27658_13_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram156_run0.bind (run row27658Orientation.signs 27 0x605360725362765165bab5a663956175b593b6837632653261328671862165ba86b9b6a5b695639561759840954065bab6952174b593))).map Grid.toRows)
private def box27658_13_gram156_run32 : Option (Grid 12) := box27658_13_gram156_run32Rows.map Grid.ofRows
private theorem box27658_13_gram156_run32_eq : (box27658_13_gram156_run0.bind (run row27658Orientation.signs 27 0x605360725362765165bab5a663956175b593b6837632653261328671862165ba86b9b6a5b695639561759840954065bab6952174b593)) = box27658_13_gram156_run32 := by decide +kernel

private theorem box27658_13_gram156_run : box27658_13_gram155_left.bind (run row27658Orientation.signs 59 0x605360725362765165bab5a663956175b593b6837632653261328671862165ba86b9b6a5b695639561759840954065bab6952174b593985390536532613250314270954065bab695b59365735273905353415041403182709540b3846173507390537632857154714371827180715071327021707310) = box27658_13_gram156_run32 :=
  run_from_eq row27658Orientation.signs 32 27 0x605360725362765165bab5a663956175b593b6837632653261328671862165ba86b9b6a5b695639561759840954065bab6952174b593985390536532613250314270954065bab695b59365735273905353415041403182709540b3846173507390537632857154714371827180715071327021707310 box27658_13_gram156_run0_eq (box27658_13_gram156_run32_eq)

def box27658_13_gram156 : Tree 12 := .close 59 0x605360725362765165bab5a663956175b593b6837632653261328671862165ba86b9b6a5b695639561759840954065bab6952174b593985390536532613250314270954065bab695b59365735273905353415041403182709540b3846173507390537632857154714371827180715071327021707310
private theorem box27658_13_gram156_checked : box27658_13_gram156.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram155_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram156_run (by decide +kernel)

private def box27658_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram155_right.bind (run row27658Orientation.signs 32 0x9563635265bab5a6b621b296b6a5b695b284b593b1939253615265326132b2818271527142712170954065bab69591742174b593b193657390535341427097409540b3845074905376328471547143715071407132707310))).map Grid.toRows)
private def box27658_13_gram157_run0 : Option (Grid 12) := box27658_13_gram157_run0Rows.map Grid.ofRows
private theorem box27658_13_gram157_run0_eq : (box27658_13_gram155_right.bind (run row27658Orientation.signs 32 0x9563635265bab5a6b621b296b6a5b695b284b593b1939253615265326132b2818271527142712170954065bab69591742174b593b193657390535341427097409540b3845074905376328471547143715071407132707310)) = box27658_13_gram157_run0 := by decide +kernel

private def box27658_13_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram157_run0.bind (run row27658Orientation.signs 12 0x9563635265bab5a6b621b296b6a5b695b284b593b1939253))).map Grid.toRows)
private def box27658_13_gram157_run32 : Option (Grid 12) := box27658_13_gram157_run32Rows.map Grid.ofRows
private theorem box27658_13_gram157_run32_eq : (box27658_13_gram157_run0.bind (run row27658Orientation.signs 12 0x9563635265bab5a6b621b296b6a5b695b284b593b1939253)) = box27658_13_gram157_run32 := by decide +kernel

private theorem box27658_13_gram157_run : box27658_13_gram155_right.bind (run row27658Orientation.signs 44 0x9563635265bab5a6b621b296b6a5b695b284b593b1939253615265326132b2818271527142712170954065bab69591742174b593b193657390535341427097409540b3845074905376328471547143715071407132707310) = box27658_13_gram157_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0x9563635265bab5a6b621b296b6a5b695b284b593b1939253615265326132b2818271527142712170954065bab69591742174b593b193657390535341427097409540b3845074905376328471547143715071407132707310 box27658_13_gram157_run0_eq (box27658_13_gram157_run32_eq)

def box27658_13_gram157 : Tree 12 := .close 44 0x9563635265bab5a6b621b296b6a5b695b284b593b1939253615265326132b2818271527142712170954065bab69591742174b593b193657390535341427097409540b3845074905376328471547143715071407132707310
private theorem box27658_13_gram157_checked : box27658_13_gram157.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram155_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram157_run (by decide +kernel)

def box27658_13_gram155 : Tree 12 := .split 14 0xb2909540b08392539053534140319540867376324371507132707310 1 7 (-85122470935312) box27658_13_gram156 box27658_13_gram157
private theorem box27658_13_gram155_checked : box27658_13_gram155.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram151_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram155_run box27658_13_gram155_left_eq box27658_13_gram155_right_eq box27658_13_gram156_checked box27658_13_gram157_checked

def box27658_13_gram151 : Tree 12 := .split 9 0xb193914085414031b3844253847154714371 0 7 (108425094046128) box27658_13_gram152 box27658_13_gram155
private theorem box27658_13_gram151_checked : box27658_13_gram151.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram145_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram151_run box27658_13_gram151_left_eq box27658_13_gram151_right_eq box27658_13_gram152_checked box27658_13_gram155_checked

def box27658_13_gram145 : Tree 12 := .split 2 0x32707310 1 7 (-87857717546406) box27658_13_gram146 box27658_13_gram151
theorem box27658_13_gram145_checked : box27658_13_gram145.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram137_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram145_run box27658_13_gram145_left_eq box27658_13_gram145_right_eq box27658_13_gram146_checked box27658_13_gram151_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
