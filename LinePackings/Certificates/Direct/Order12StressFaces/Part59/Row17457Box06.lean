module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17457 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17457_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17457Pattern row17457Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box17457_6_start : Option (Grid 12) := box17457_6_startRows.map Grid.ofRows
private theorem box17457_6_start_eq : (some (angleStart row17457Pattern row17457Cuts (206004498580110, 206373934487043))) = box17457_6_start := by decide +kernel

private theorem box17457_6_gram0_run : box17457_6_start.bind (run row17457Orientation.signs 0 0x0) = box17457_6_start :=
  run_from_zero row17457Orientation.signs 0 box17457_6_start

private def box17457_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_start 0 0 3 5 (-113219021286511) false).map Grid.toRows)
private def box17457_6_gram0_left : Option (Grid 12) := box17457_6_gram0_leftRows.map Grid.ofRows
private theorem box17457_6_gram0_left_eq : splitChild? row17457Orientation.signs box17457_6_start 0 0 3 5 (-113219021286511) false = box17457_6_gram0_left := by decide +kernel

private def box17457_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_start 0 0 3 5 (-113219021286511) true).map Grid.toRows)
private def box17457_6_gram0_right : Option (Grid 12) := box17457_6_gram0_rightRows.map Grid.ofRows
private theorem box17457_6_gram0_right_eq : splitChild? row17457Orientation.signs box17457_6_start 0 0 3 5 (-113219021286511) true = box17457_6_gram0_right := by decide +kernel

private def box17457_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram0_left.bind (run row17457Orientation.signs 32 0xb6a7639571b451b4504387b2705276426532b581b2413241403140216340213064204320421053b8b54350437432513232414031b3214021214021304320b24132414031214021304320324140314021213043203241403121304320324140312130432032414031213043203241403121304320ba42b6423241403121303210437521b442537352))).map Grid.toRows)
private def box17457_6_gram1_run0 : Option (Grid 12) := box17457_6_gram1_run0Rows.map Grid.ofRows
private theorem box17457_6_gram1_run0_eq : (box17457_6_gram0_left.bind (run row17457Orientation.signs 32 0xb6a7639571b451b4504387b2705276426532b581b2413241403140216340213064204320421053b8b54350437432513232414031b3214021214021304320b24132414031214021304320324140314021213043203241403121304320324140312130432032414031213043203241403121304320ba42b6423241403121303210437521b442537352)) = box17457_6_gram1_run0 := by decide +kernel

private def box17457_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram1_run0.bind (run row17457Orientation.signs 32 0xb6a7639571b451b4504387b2705276426532b581b2413241403140216340213064204320421053b8b54350437432513232414031b3214021214021304320b2413241403121402130))).map Grid.toRows)
private def box17457_6_gram1_run32 : Option (Grid 12) := box17457_6_gram1_run32Rows.map Grid.ofRows
private theorem box17457_6_gram1_run32_eq : (box17457_6_gram1_run0.bind (run row17457Orientation.signs 32 0xb6a7639571b451b4504387b2705276426532b581b2413241403140216340213064204320421053b8b54350437432513232414031b3214021214021304320b2413241403121402130)) = box17457_6_gram1_run32 := by decide +kernel

private def box17457_6_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram1_run32.bind (run row17457Orientation.signs 4 0xb6a7639571b451b4))).map Grid.toRows)
private def box17457_6_gram1_run64 : Option (Grid 12) := box17457_6_gram1_run64Rows.map Grid.ofRows
private theorem box17457_6_gram1_run64_eq : (box17457_6_gram1_run32.bind (run row17457Orientation.signs 4 0xb6a7639571b451b4)) = box17457_6_gram1_run64 := by decide +kernel

private theorem box17457_6_gram1_run : box17457_6_gram0_left.bind (run row17457Orientation.signs 68 0xb6a7639571b451b4504387b2705276426532b581b2413241403140216340213064204320421053b8b54350437432513232414031b3214021214021304320b24132414031214021304320324140314021213043203241403121304320324140312130432032414031213043203241403121304320ba42b6423241403121303210437521b442537352) = box17457_6_gram1_run64 :=
  run_from_eq row17457Orientation.signs 32 36 0xb6a7639571b451b4504387b2705276426532b581b2413241403140216340213064204320421053b8b54350437432513232414031b3214021214021304320b24132414031214021304320324140314021213043203241403121304320324140312130432032414031213043203241403121304320ba42b6423241403121303210437521b442537352 box17457_6_gram1_run0_eq (run_from_eq row17457Orientation.signs 32 4 0xb6a7639571b451b4504387b2705276426532b581b2413241403140216340213064204320421053b8b54350437432513232414031b3214021214021304320b2413241403121402130 box17457_6_gram1_run32_eq (box17457_6_gram1_run64_eq))

private def box17457_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram1_run64 0 0 0 5 (72815639367044) false).map Grid.toRows)
private def box17457_6_gram1_left : Option (Grid 12) := box17457_6_gram1_leftRows.map Grid.ofRows
private theorem box17457_6_gram1_left_eq : splitChild? row17457Orientation.signs box17457_6_gram1_run64 0 0 0 5 (72815639367044) false = box17457_6_gram1_left := by decide +kernel

private def box17457_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram1_run64 0 0 0 5 (72815639367044) true).map Grid.toRows)
private def box17457_6_gram1_right : Option (Grid 12) := box17457_6_gram1_rightRows.map Grid.ofRows
private theorem box17457_6_gram1_right_eq : splitChild? row17457Orientation.signs box17457_6_gram1_run64 0 0 0 5 (72815639367044) true = box17457_6_gram1_right := by decide +kernel

private def box17457_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram1_left.bind (run row17457Orientation.signs 19 0xb0868695b054985340538672b07253627062506270526052803287b165907650715065207120))).map Grid.toRows)
private def box17457_6_gram2_run0 : Option (Grid 12) := box17457_6_gram2_run0Rows.map Grid.ofRows
private theorem box17457_6_gram2_run0_eq : (box17457_6_gram1_left.bind (run row17457Orientation.signs 19 0xb0868695b054985340538672b07253627062506270526052803287b165907650715065207120)) = box17457_6_gram2_run0 := by decide +kernel

private theorem box17457_6_gram2_run : box17457_6_gram1_left.bind (run row17457Orientation.signs 19 0xb0868695b054985340538672b07253627062506270526052803287b165907650715065207120) = box17457_6_gram2_run0 :=
  box17457_6_gram2_run0_eq

def box17457_6_gram2 : Tree 12 := .close 19 0xb0868695b054985340538672b07253627062506270526052803287b165907650715065207120
private theorem box17457_6_gram2_checked : box17457_6_gram2.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box17457_6_gram2_run (by decide +kernel)

private def box17457_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram1_right.bind (run row17457Orientation.signs 26 0xb08686958095b05480546593849398534053b5439043504386724052653287b132414031b3214350715063402130642071205310))).map Grid.toRows)
private def box17457_6_gram3_run0 : Option (Grid 12) := box17457_6_gram3_run0Rows.map Grid.ofRows
private theorem box17457_6_gram3_run0_eq : (box17457_6_gram1_right.bind (run row17457Orientation.signs 26 0xb08686958095b05480546593849398534053b5439043504386724052653287b132414031b3214350715063402130642071205310)) = box17457_6_gram3_run0 := by decide +kernel

private theorem box17457_6_gram3_run : box17457_6_gram1_right.bind (run row17457Orientation.signs 26 0xb08686958095b05480546593849398534053b5439043504386724052653287b132414031b3214350715063402130642071205310) = box17457_6_gram3_run0 :=
  box17457_6_gram3_run0_eq

def box17457_6_gram3 : Tree 12 := .close 26 0xb08686958095b05480546593849398534053b5439043504386724052653287b132414031b3214350715063402130642071205310
private theorem box17457_6_gram3_checked : box17457_6_gram3.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box17457_6_gram3_run (by decide +kernel)

def box17457_6_gram1 : Tree 12 := .split 68 0xb6a7639571b451b4504387b2705276426532b581b2413241403140216340213064204320421053b8b54350437432513232414031b3214021214021304320b24132414031214021304320324140314021213043203241403121304320324140312130432032414031213043203241403121304320ba42b6423241403121303210437521b442537352 0 5 (72815639367044) box17457_6_gram2 box17457_6_gram3
private theorem box17457_6_gram1_checked : box17457_6_gram1.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box17457_6_gram1_run box17457_6_gram1_left_eq box17457_6_gram1_right_eq box17457_6_gram2_checked box17457_6_gram3_checked

private theorem box17457_6_gram4_run : box17457_6_gram0_right.bind (run row17457Orientation.signs 0 0x0) = box17457_6_gram0_right :=
  run_from_zero row17457Orientation.signs 0 box17457_6_gram0_right

private def box17457_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram0_right 0 0 0 5 (113067080923116) false).map Grid.toRows)
private def box17457_6_gram4_left : Option (Grid 12) := box17457_6_gram4_leftRows.map Grid.ofRows
private theorem box17457_6_gram4_left_eq : splitChild? row17457Orientation.signs box17457_6_gram0_right 0 0 0 5 (113067080923116) false = box17457_6_gram4_left := by decide +kernel

private def box17457_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram0_right 0 0 0 5 (113067080923116) true).map Grid.toRows)
private def box17457_6_gram4_right : Option (Grid 12) := box17457_6_gram4_rightRows.map Grid.ofRows
private theorem box17457_6_gram4_right_eq : splitChild? row17457Orientation.signs box17457_6_gram0_right 0 0 0 5 (113067080923116) true = box17457_6_gram4_right := by decide +kernel

private def box17457_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram4_left.bind (run row17457Orientation.signs 1 0x7052))).map Grid.toRows)
private def box17457_6_gram5_run0 : Option (Grid 12) := box17457_6_gram5_run0Rows.map Grid.ofRows
private theorem box17457_6_gram5_run0_eq : (box17457_6_gram4_left.bind (run row17457Orientation.signs 1 0x7052)) = box17457_6_gram5_run0 := by decide +kernel

private theorem box17457_6_gram5_run : box17457_6_gram4_left.bind (run row17457Orientation.signs 1 0x7052) = box17457_6_gram5_run0 :=
  box17457_6_gram5_run0_eq

private def box17457_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram5_run0 0 0 3 5 (-66641564686245) false).map Grid.toRows)
private def box17457_6_gram5_left : Option (Grid 12) := box17457_6_gram5_leftRows.map Grid.ofRows
private theorem box17457_6_gram5_left_eq : splitChild? row17457Orientation.signs box17457_6_gram5_run0 0 0 3 5 (-66641564686245) false = box17457_6_gram5_left := by decide +kernel

private def box17457_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram5_run0 0 0 3 5 (-66641564686245) true).map Grid.toRows)
private def box17457_6_gram5_right : Option (Grid 12) := box17457_6_gram5_rightRows.map Grid.ofRows
private theorem box17457_6_gram5_right_eq : splitChild? row17457Orientation.signs box17457_6_gram5_run0 0 0 3 5 (-66641564686245) true = box17457_6_gram5_right := by decide +kernel

private theorem box17457_6_gram6_run : box17457_6_gram5_left.bind (run row17457Orientation.signs 0 0x0) = box17457_6_gram5_left :=
  run_from_zero row17457Orientation.signs 0 box17457_6_gram5_left

private def box17457_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram5_left 0 0 0 5 (68793954102994) false).map Grid.toRows)
private def box17457_6_gram6_left : Option (Grid 12) := box17457_6_gram6_leftRows.map Grid.ofRows
private theorem box17457_6_gram6_left_eq : splitChild? row17457Orientation.signs box17457_6_gram5_left 0 0 0 5 (68793954102994) false = box17457_6_gram6_left := by decide +kernel

private def box17457_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram5_left 0 0 0 5 (68793954102994) true).map Grid.toRows)
private def box17457_6_gram6_right : Option (Grid 12) := box17457_6_gram6_rightRows.map Grid.ofRows
private theorem box17457_6_gram6_right_eq : splitChild? row17457Orientation.signs box17457_6_gram5_left 0 0 0 5 (68793954102994) true = box17457_6_gram6_right := by decide +kernel

private def box17457_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram6_left.bind (run row17457Orientation.signs 9 0x60a5a0757062506270526052659076506520))).map Grid.toRows)
private def box17457_6_gram7_run0 : Option (Grid 12) := box17457_6_gram7_run0Rows.map Grid.ofRows
private theorem box17457_6_gram7_run0_eq : (box17457_6_gram6_left.bind (run row17457Orientation.signs 9 0x60a5a0757062506270526052659076506520)) = box17457_6_gram7_run0 := by decide +kernel

private theorem box17457_6_gram7_run : box17457_6_gram6_left.bind (run row17457Orientation.signs 9 0x60a5a0757062506270526052659076506520) = box17457_6_gram7_run0 :=
  box17457_6_gram7_run0_eq

def box17457_6_gram7 : Tree 12 := .close 9 0x60a5a0757062506270526052659076506520
private theorem box17457_6_gram7_checked : box17457_6_gram7.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box17457_6_gram7_run (by decide +kernel)

private def box17457_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram6_right.bind (run row17457Orientation.signs 2 0x65907650))).map Grid.toRows)
private def box17457_6_gram8_run0 : Option (Grid 12) := box17457_6_gram8_run0Rows.map Grid.ofRows
private theorem box17457_6_gram8_run0_eq : (box17457_6_gram6_right.bind (run row17457Orientation.signs 2 0x65907650)) = box17457_6_gram8_run0 := by decide +kernel

private theorem box17457_6_gram8_run : box17457_6_gram6_right.bind (run row17457Orientation.signs 2 0x65907650) = box17457_6_gram8_run0 :=
  box17457_6_gram8_run0_eq

private def box17457_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram8_run0 0 0 3 5 (-89930292986378) false).map Grid.toRows)
private def box17457_6_gram8_left : Option (Grid 12) := box17457_6_gram8_leftRows.map Grid.ofRows
private theorem box17457_6_gram8_left_eq : splitChild? row17457Orientation.signs box17457_6_gram8_run0 0 0 3 5 (-89930292986378) false = box17457_6_gram8_left := by decide +kernel

private def box17457_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram8_run0 0 0 3 5 (-89930292986378) true).map Grid.toRows)
private def box17457_6_gram8_right : Option (Grid 12) := box17457_6_gram8_rightRows.map Grid.ofRows
private theorem box17457_6_gram8_right_eq : splitChild? row17457Orientation.signs box17457_6_gram8_run0 0 0 3 5 (-89930292986378) true = box17457_6_gram8_right := by decide +kernel

private def box17457_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram8_left.bind (run row17457Orientation.signs 32 0x87959762928140312130431097a5a985a875a8b440318490324043108795914397629281403142502130431097a5914340314310403143104031ba42328043108695b9859853425380534053b543))).map Grid.toRows)
private def box17457_6_gram9_run0 : Option (Grid 12) := box17457_6_gram9_run0Rows.map Grid.ofRows
private theorem box17457_6_gram9_run0_eq : (box17457_6_gram8_left.bind (run row17457Orientation.signs 32 0x87959762928140312130431097a5a985a875a8b440318490324043108795914397629281403142502130431097a5914340314310403143104031ba42328043108695b9859853425380534053b543)) = box17457_6_gram9_run0 := by decide +kernel

private def box17457_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram9_run0.bind (run row17457Orientation.signs 7 0x87959762928140312130431097a5))).map Grid.toRows)
private def box17457_6_gram9_run32 : Option (Grid 12) := box17457_6_gram9_run32Rows.map Grid.ofRows
private theorem box17457_6_gram9_run32_eq : (box17457_6_gram9_run0.bind (run row17457Orientation.signs 7 0x87959762928140312130431097a5)) = box17457_6_gram9_run32 := by decide +kernel

private theorem box17457_6_gram9_run : box17457_6_gram8_left.bind (run row17457Orientation.signs 39 0x87959762928140312130431097a5a985a875a8b440318490324043108795914397629281403142502130431097a5914340314310403143104031ba42328043108695b9859853425380534053b543) = box17457_6_gram9_run32 :=
  run_from_eq row17457Orientation.signs 32 7 0x87959762928140312130431097a5a985a875a8b440318490324043108795914397629281403142502130431097a5914340314310403143104031ba42328043108695b9859853425380534053b543 box17457_6_gram9_run0_eq (box17457_6_gram9_run32_eq)

private def box17457_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram9_run32 0 0 0 5 (90930517513055) false).map Grid.toRows)
private def box17457_6_gram9_left : Option (Grid 12) := box17457_6_gram9_leftRows.map Grid.ofRows
private theorem box17457_6_gram9_left_eq : splitChild? row17457Orientation.signs box17457_6_gram9_run32 0 0 0 5 (90930517513055) false = box17457_6_gram9_left := by decide +kernel

private def box17457_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram9_run32 0 0 0 5 (90930517513055) true).map Grid.toRows)
private def box17457_6_gram9_right : Option (Grid 12) := box17457_6_gram9_rightRows.map Grid.ofRows
private theorem box17457_6_gram9_right_eq : splitChild? row17457Orientation.signs box17457_6_gram9_run32 0 0 0 5 (90930517513055) true = box17457_6_gram9_right := by decide +kernel

private def box17457_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram9_left.bind (run row17457Orientation.signs 20 0x639563856583867287b17150869563958295926587b2706276506520b28770656052659051306520))).map Grid.toRows)
private def box17457_6_gram10_run0 : Option (Grid 12) := box17457_6_gram10_run0Rows.map Grid.ofRows
private theorem box17457_6_gram10_run0_eq : (box17457_6_gram9_left.bind (run row17457Orientation.signs 20 0x639563856583867287b17150869563958295926587b2706276506520b28770656052659051306520)) = box17457_6_gram10_run0 := by decide +kernel

private theorem box17457_6_gram10_run : box17457_6_gram9_left.bind (run row17457Orientation.signs 20 0x639563856583867287b17150869563958295926587b2706276506520b28770656052659051306520) = box17457_6_gram10_run0 :=
  box17457_6_gram10_run0_eq

def box17457_6_gram10 : Tree 12 := .close 20 0x639563856583867287b17150869563958295926587b2706276506520b28770656052659051306520
private theorem box17457_6_gram10_checked : box17457_6_gram10.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box17457_6_gram10_run (by decide +kernel)

private def box17457_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram9_right.bind (run row17457Orientation.signs 32 0x60b8b6a7b096b094b943904376a2b672b64286328091b981b281ba51b2414031b321869064909180425021503240514021404310a2968295a9859485a875a8b4b154b054849380534053914390434052ba428091b581b2819281b241403176504350425021505130))).map Grid.toRows)
private def box17457_6_gram11_run0 : Option (Grid 12) := box17457_6_gram11_run0Rows.map Grid.ofRows
private theorem box17457_6_gram11_run0_eq : (box17457_6_gram9_right.bind (run row17457Orientation.signs 32 0x60b8b6a7b096b094b943904376a2b672b64286328091b981b281ba51b2414031b321869064909180425021503240514021404310a2968295a9859485a875a8b4b154b054849380534053914390434052ba428091b581b2819281b241403176504350425021505130)) = box17457_6_gram11_run0 := by decide +kernel

private def box17457_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram11_run0.bind (run row17457Orientation.signs 20 0x60b8b6a7b096b094b943904376a2b672b64286328091b981b281ba51b2414031b321869064909180))).map Grid.toRows)
private def box17457_6_gram11_run32 : Option (Grid 12) := box17457_6_gram11_run32Rows.map Grid.ofRows
private theorem box17457_6_gram11_run32_eq : (box17457_6_gram11_run0.bind (run row17457Orientation.signs 20 0x60b8b6a7b096b094b943904376a2b672b64286328091b981b281ba51b2414031b321869064909180)) = box17457_6_gram11_run32 := by decide +kernel

private theorem box17457_6_gram11_run : box17457_6_gram9_right.bind (run row17457Orientation.signs 52 0x60b8b6a7b096b094b943904376a2b672b64286328091b981b281ba51b2414031b321869064909180425021503240514021404310a2968295a9859485a875a8b4b154b054849380534053914390434052ba428091b581b2819281b241403176504350425021505130) = box17457_6_gram11_run32 :=
  run_from_eq row17457Orientation.signs 32 20 0x60b8b6a7b096b094b943904376a2b672b64286328091b981b281ba51b2414031b321869064909180425021503240514021404310a2968295a9859485a875a8b4b154b054849380534053914390434052ba428091b581b2819281b241403176504350425021505130 box17457_6_gram11_run0_eq (box17457_6_gram11_run32_eq)

def box17457_6_gram11 : Tree 12 := .close 52 0x60b8b6a7b096b094b943904376a2b672b64286328091b981b281ba51b2414031b321869064909180425021503240514021404310a2968295a9859485a875a8b4b154b054849380534053914390434052ba428091b581b2819281b241403176504350425021505130
private theorem box17457_6_gram11_checked : box17457_6_gram11.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box17457_6_gram11_run (by decide +kernel)

def box17457_6_gram9 : Tree 12 := .split 39 0x87959762928140312130431097a5a985a875a8b440318490324043108795914397629281403142502130431097a5914340314310403143104031ba42328043108695b9859853425380534053b543 0 5 (90930517513055) box17457_6_gram10 box17457_6_gram11
private theorem box17457_6_gram9_checked : box17457_6_gram9.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box17457_6_gram9_run box17457_6_gram9_left_eq box17457_6_gram9_right_eq box17457_6_gram10_checked box17457_6_gram11_checked

private def box17457_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram8_right.bind (run row17457Orientation.signs 1 0x9853))).map Grid.toRows)
private def box17457_6_gram12_run0 : Option (Grid 12) := box17457_6_gram12_run0Rows.map Grid.ofRows
private theorem box17457_6_gram12_run0_eq : (box17457_6_gram8_right.bind (run row17457Orientation.signs 1 0x9853)) = box17457_6_gram12_run0 := by decide +kernel

private theorem box17457_6_gram12_run : box17457_6_gram8_right.bind (run row17457Orientation.signs 1 0x9853) = box17457_6_gram12_run0 :=
  box17457_6_gram12_run0_eq

private def box17457_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram12_run0 0 0 0 5 (90930517513055) false).map Grid.toRows)
private def box17457_6_gram12_left : Option (Grid 12) := box17457_6_gram12_leftRows.map Grid.ofRows
private theorem box17457_6_gram12_left_eq : splitChild? row17457Orientation.signs box17457_6_gram12_run0 0 0 0 5 (90930517513055) false = box17457_6_gram12_left := by decide +kernel

private def box17457_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram12_run0 0 0 0 5 (90930517513055) true).map Grid.toRows)
private def box17457_6_gram12_right : Option (Grid 12) := box17457_6_gram12_rightRows.map Grid.ofRows
private theorem box17457_6_gram12_right_eq : splitChild? row17457Orientation.signs box17457_6_gram12_run0 0 0 0 5 (90930517513055) true = box17457_6_gram12_right := by decide +kernel

private def box17457_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram12_left.bind (run row17457Orientation.signs 27 0x76a576828672756287b16590715076206520869590838053706260528032659076503250321080957065905360526590215051306520))).map Grid.toRows)
private def box17457_6_gram13_run0 : Option (Grid 12) := box17457_6_gram13_run0Rows.map Grid.ofRows
private theorem box17457_6_gram13_run0_eq : (box17457_6_gram12_left.bind (run row17457Orientation.signs 27 0x76a576828672756287b16590715076206520869590838053706260528032659076503250321080957065905360526590215051306520)) = box17457_6_gram13_run0 := by decide +kernel

private theorem box17457_6_gram13_run : box17457_6_gram12_left.bind (run row17457Orientation.signs 27 0x76a576828672756287b16590715076206520869590838053706260528032659076503250321080957065905360526590215051306520) = box17457_6_gram13_run0 :=
  box17457_6_gram13_run0_eq

def box17457_6_gram13 : Tree 12 := .close 27 0x76a576828672756287b16590715076206520869590838053706260528032659076503250321080957065905360526590215051306520
private theorem box17457_6_gram13_checked : box17457_6_gram13.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box17457_6_gram13_run (by decide +kernel)

private def box17457_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram12_right.bind (run row17457Orientation.signs 10 0x4031431040317120431040534031765021505130))).map Grid.toRows)
private def box17457_6_gram14_run0 : Option (Grid 12) := box17457_6_gram14_run0Rows.map Grid.ofRows
private theorem box17457_6_gram14_run0_eq : (box17457_6_gram12_right.bind (run row17457Orientation.signs 10 0x4031431040317120431040534031765021505130)) = box17457_6_gram14_run0 := by decide +kernel

private theorem box17457_6_gram14_run : box17457_6_gram12_right.bind (run row17457Orientation.signs 10 0x4031431040317120431040534031765021505130) = box17457_6_gram14_run0 :=
  box17457_6_gram14_run0_eq

private def box17457_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram14_run0 0 0 3 5 (-78285928836312) false).map Grid.toRows)
private def box17457_6_gram14_left : Option (Grid 12) := box17457_6_gram14_leftRows.map Grid.ofRows
private theorem box17457_6_gram14_left_eq : splitChild? row17457Orientation.signs box17457_6_gram14_run0 0 0 3 5 (-78285928836312) false = box17457_6_gram14_left := by decide +kernel

private def box17457_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram14_run0 0 0 3 5 (-78285928836312) true).map Grid.toRows)
private def box17457_6_gram14_right : Option (Grid 12) := box17457_6_gram14_rightRows.map Grid.ofRows
private theorem box17457_6_gram14_right_eq : splitChild? row17457Orientation.signs box17457_6_gram14_run0 0 0 3 5 (-78285928836312) true = box17457_6_gram14_right := by decide +kernel

private def box17457_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram14_left.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a0949043ba91b9814031a96043109485a9758193845391439043a1829762a062a041403191804310a2968295a9859485a875a8b481938453925391438762ba428091b28140318690918021503240514043108295819392539143809192814031849091804250324043108695b985a1549853425380534053b543914340314350425021505130))).map Grid.toRows)
private def box17457_6_gram15_run0 : Option (Grid 12) := box17457_6_gram15_run0Rows.map Grid.ofRows
private theorem box17457_6_gram15_run0_eq : (box17457_6_gram14_left.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a0949043ba91b9814031a96043109485a9758193845391439043a1829762a062a041403191804310a2968295a9859485a875a8b481938453925391438762ba428091b28140318690918021503240514043108295819392539143809192814031849091804250324043108695b985a1549853425380534053b543914340314350425021505130)) = box17457_6_gram15_run0 := by decide +kernel

private def box17457_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram15_run0.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a0949043ba91b9814031a96043109485a9758193845391439043a1829762a062a041403191804310a2968295a9859485a875a8b481938453925391438762ba428091b2814031))).map Grid.toRows)
private def box17457_6_gram15_run32 : Option (Grid 12) := box17457_6_gram15_run32Rows.map Grid.ofRows
private theorem box17457_6_gram15_run32_eq : (box17457_6_gram15_run0.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a0949043ba91b9814031a96043109485a9758193845391439043a1829762a062a041403191804310a2968295a9859485a875a8b481938453925391438762ba428091b2814031)) = box17457_6_gram15_run32 := by decide +kernel

private def box17457_6_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram15_run32.bind (run row17457Orientation.signs 6 0xa096a9b4b9a4a0949043ba91))).map Grid.toRows)
private def box17457_6_gram15_run64 : Option (Grid 12) := box17457_6_gram15_run64Rows.map Grid.ofRows
private theorem box17457_6_gram15_run64_eq : (box17457_6_gram15_run32.bind (run row17457Orientation.signs 6 0xa096a9b4b9a4a0949043ba91)) = box17457_6_gram15_run64 := by decide +kernel

private theorem box17457_6_gram15_run : box17457_6_gram14_left.bind (run row17457Orientation.signs 70 0xa096a9b4b9a4a0949043ba91b9814031a96043109485a9758193845391439043a1829762a062a041403191804310a2968295a9859485a875a8b481938453925391438762ba428091b28140318690918021503240514043108295819392539143809192814031849091804250324043108695b985a1549853425380534053b543914340314350425021505130) = box17457_6_gram15_run64 :=
  run_from_eq row17457Orientation.signs 32 38 0xa096a9b4b9a4a0949043ba91b9814031a96043109485a9758193845391439043a1829762a062a041403191804310a2968295a9859485a875a8b481938453925391438762ba428091b28140318690918021503240514043108295819392539143809192814031849091804250324043108695b985a1549853425380534053b543914340314350425021505130 box17457_6_gram15_run0_eq (run_from_eq row17457Orientation.signs 32 6 0xa096a9b4b9a4a0949043ba91b9814031a96043109485a9758193845391439043a1829762a062a041403191804310a2968295a9859485a875a8b481938453925391438762ba428091b2814031 box17457_6_gram15_run32_eq (box17457_6_gram15_run64_eq))

def box17457_6_gram15 : Tree 12 := .close 70 0xa096a9b4b9a4a0949043ba91b9814031a96043109485a9758193845391439043a1829762a062a041403191804310a2968295a9859485a875a8b481938453925391438762ba428091b28140318690918021503240514043108295819392539143809192814031849091804250324043108695b985a1549853425380534053b543914340314350425021505130
private theorem box17457_6_gram15_checked : box17457_6_gram15.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box17457_6_gram15_run (by decide +kernel)

private def box17457_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram14_right.bind (run row17457Orientation.signs 21 0x87627650b287829570658762869076509250926592536052659032108695809598539053805321505130))).map Grid.toRows)
private def box17457_6_gram16_run0 : Option (Grid 12) := box17457_6_gram16_run0Rows.map Grid.ofRows
private theorem box17457_6_gram16_run0_eq : (box17457_6_gram14_right.bind (run row17457Orientation.signs 21 0x87627650b287829570658762869076509250926592536052659032108695809598539053805321505130)) = box17457_6_gram16_run0 := by decide +kernel

private theorem box17457_6_gram16_run : box17457_6_gram14_right.bind (run row17457Orientation.signs 21 0x87627650b287829570658762869076509250926592536052659032108695809598539053805321505130) = box17457_6_gram16_run0 :=
  box17457_6_gram16_run0_eq

private def box17457_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram16_run0 0 0 0 5 (101998799218085) false).map Grid.toRows)
private def box17457_6_gram16_left : Option (Grid 12) := box17457_6_gram16_leftRows.map Grid.ofRows
private theorem box17457_6_gram16_left_eq : splitChild? row17457Orientation.signs box17457_6_gram16_run0 0 0 0 5 (101998799218085) false = box17457_6_gram16_left := by decide +kernel

private def box17457_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram16_run0 0 0 0 5 (101998799218085) true).map Grid.toRows)
private def box17457_6_gram16_right : Option (Grid 12) := box17457_6_gram16_rightRows.map Grid.ofRows
private theorem box17457_6_gram16_right_eq : splitChild? row17457Orientation.signs box17457_6_gram16_run0 0 0 0 5 (101998799218085) true = box17457_6_gram16_right := by decide +kernel

private def box17457_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram16_left.bind (run row17457Orientation.signs 10 0x867287b186907150813070659053805387b26590))).map Grid.toRows)
private def box17457_6_gram17_run0 : Option (Grid 12) := box17457_6_gram17_run0Rows.map Grid.ofRows
private theorem box17457_6_gram17_run0_eq : (box17457_6_gram16_left.bind (run row17457Orientation.signs 10 0x867287b186907150813070659053805387b26590)) = box17457_6_gram17_run0 := by decide +kernel

private theorem box17457_6_gram17_run : box17457_6_gram16_left.bind (run row17457Orientation.signs 10 0x867287b186907150813070659053805387b26590) = box17457_6_gram17_run0 :=
  box17457_6_gram17_run0_eq

def box17457_6_gram17 : Tree 12 := .close 10 0x867287b186907150813070659053805387b26590
private theorem box17457_6_gram17_checked : box17457_6_gram17.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box17457_6_gram17_run (by decide +kernel)

private def box17457_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram16_right.bind (run row17457Orientation.signs 14 0x876287b186907150813082b770659053805387b2b281659021505130))).map Grid.toRows)
private def box17457_6_gram18_run0 : Option (Grid 12) := box17457_6_gram18_run0Rows.map Grid.ofRows
private theorem box17457_6_gram18_run0_eq : (box17457_6_gram16_right.bind (run row17457Orientation.signs 14 0x876287b186907150813082b770659053805387b2b281659021505130)) = box17457_6_gram18_run0 := by decide +kernel

private theorem box17457_6_gram18_run : box17457_6_gram16_right.bind (run row17457Orientation.signs 14 0x876287b186907150813082b770659053805387b2b281659021505130) = box17457_6_gram18_run0 :=
  box17457_6_gram18_run0_eq

def box17457_6_gram18 : Tree 12 := .close 14 0x876287b186907150813082b770659053805387b2b281659021505130
private theorem box17457_6_gram18_checked : box17457_6_gram18.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box17457_6_gram18_run (by decide +kernel)

def box17457_6_gram16 : Tree 12 := .split 21 0x87627650b287829570658762869076509250926592536052659032108695809598539053805321505130 0 5 (101998799218085) box17457_6_gram17 box17457_6_gram18
private theorem box17457_6_gram16_checked : box17457_6_gram16.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box17457_6_gram16_run box17457_6_gram16_left_eq box17457_6_gram16_right_eq box17457_6_gram17_checked box17457_6_gram18_checked

def box17457_6_gram14 : Tree 12 := .split 10 0x4031431040317120431040534031765021505130 3 5 (-78285928836312) box17457_6_gram15 box17457_6_gram16
private theorem box17457_6_gram14_checked : box17457_6_gram14.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box17457_6_gram14_run box17457_6_gram14_left_eq box17457_6_gram14_right_eq box17457_6_gram15_checked box17457_6_gram16_checked

def box17457_6_gram12 : Tree 12 := .split 1 0x9853 0 5 (90930517513055) box17457_6_gram13 box17457_6_gram14
private theorem box17457_6_gram12_checked : box17457_6_gram12.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box17457_6_gram12_run box17457_6_gram12_left_eq box17457_6_gram12_right_eq box17457_6_gram13_checked box17457_6_gram14_checked

def box17457_6_gram8 : Tree 12 := .split 2 0x65907650 3 5 (-89930292986378) box17457_6_gram9 box17457_6_gram12
private theorem box17457_6_gram8_checked : box17457_6_gram8.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box17457_6_gram8_run box17457_6_gram8_left_eq box17457_6_gram8_right_eq box17457_6_gram9_checked box17457_6_gram12_checked

def box17457_6_gram6 : Tree 12 := .split 0 0x0 0 5 (68793954102994) box17457_6_gram7 box17457_6_gram8
private theorem box17457_6_gram6_checked : box17457_6_gram6.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box17457_6_gram6_run box17457_6_gram6_left_eq box17457_6_gram6_right_eq box17457_6_gram7_checked box17457_6_gram8_checked

private def box17457_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram5_right.bind (run row17457Orientation.signs 6 0x5398b9859853b54353989853))).map Grid.toRows)
private def box17457_6_gram19_run0 : Option (Grid 12) := box17457_6_gram19_run0Rows.map Grid.ofRows
private theorem box17457_6_gram19_run0_eq : (box17457_6_gram5_right.bind (run row17457Orientation.signs 6 0x5398b9859853b54353989853)) = box17457_6_gram19_run0 := by decide +kernel

private theorem box17457_6_gram19_run : box17457_6_gram5_right.bind (run row17457Orientation.signs 6 0x5398b9859853b54353989853) = box17457_6_gram19_run0 :=
  box17457_6_gram19_run0_eq

private def box17457_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram19_run0 0 0 0 5 (68793954102994) false).map Grid.toRows)
private def box17457_6_gram19_left : Option (Grid 12) := box17457_6_gram19_leftRows.map Grid.ofRows
private theorem box17457_6_gram19_left_eq : splitChild? row17457Orientation.signs box17457_6_gram19_run0 0 0 0 5 (68793954102994) false = box17457_6_gram19_left := by decide +kernel

private def box17457_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram19_run0 0 0 0 5 (68793954102994) true).map Grid.toRows)
private def box17457_6_gram19_right : Option (Grid 12) := box17457_6_gram19_rightRows.map Grid.ofRows
private theorem box17457_6_gram19_right_eq : splitChild? row17457Orientation.signs box17457_6_gram19_run0 0 0 0 5 (68793954102994) true = box17457_6_gram19_right := by decide +kernel

private def box17457_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram19_left.bind (run row17457Orientation.signs 5 0x90659053506265906520))).map Grid.toRows)
private def box17457_6_gram20_run0 : Option (Grid 12) := box17457_6_gram20_run0Rows.map Grid.ofRows
private theorem box17457_6_gram20_run0_eq : (box17457_6_gram19_left.bind (run row17457Orientation.signs 5 0x90659053506265906520)) = box17457_6_gram20_run0 := by decide +kernel

private theorem box17457_6_gram20_run : box17457_6_gram19_left.bind (run row17457Orientation.signs 5 0x90659053506265906520) = box17457_6_gram20_run0 :=
  box17457_6_gram20_run0_eq

def box17457_6_gram20 : Tree 12 := .close 5 0x90659053506265906520
private theorem box17457_6_gram20_checked : box17457_6_gram20.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box17457_6_gram20_run (by decide +kernel)

private def box17457_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram19_right.bind (run row17457Orientation.signs 32 0xb287926592538762605240318690659043919180765021303210539880959853425390538053213032105398985321303210539898532130321053989853213053989853321053989853539886959853659021505130))).map Grid.toRows)
private def box17457_6_gram21_run0 : Option (Grid 12) := box17457_6_gram21_run0Rows.map Grid.ofRows
private theorem box17457_6_gram21_run0_eq : (box17457_6_gram19_right.bind (run row17457Orientation.signs 32 0xb287926592538762605240318690659043919180765021303210539880959853425390538053213032105398985321303210539898532130321053989853213053989853321053989853539886959853659021505130)) = box17457_6_gram21_run0 := by decide +kernel

private def box17457_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram21_run0.bind (run row17457Orientation.signs 11 0xb2879265925387626052403186906590439191807650))).map Grid.toRows)
private def box17457_6_gram21_run32 : Option (Grid 12) := box17457_6_gram21_run32Rows.map Grid.ofRows
private theorem box17457_6_gram21_run32_eq : (box17457_6_gram21_run0.bind (run row17457Orientation.signs 11 0xb2879265925387626052403186906590439191807650)) = box17457_6_gram21_run32 := by decide +kernel

private theorem box17457_6_gram21_run : box17457_6_gram19_right.bind (run row17457Orientation.signs 43 0xb287926592538762605240318690659043919180765021303210539880959853425390538053213032105398985321303210539898532130321053989853213053989853321053989853539886959853659021505130) = box17457_6_gram21_run32 :=
  run_from_eq row17457Orientation.signs 32 11 0xb287926592538762605240318690659043919180765021303210539880959853425390538053213032105398985321303210539898532130321053989853213053989853321053989853539886959853659021505130 box17457_6_gram21_run0_eq (box17457_6_gram21_run32_eq)

private def box17457_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram21_run32 0 0 0 5 (90930517513055) false).map Grid.toRows)
private def box17457_6_gram21_left : Option (Grid 12) := box17457_6_gram21_leftRows.map Grid.ofRows
private theorem box17457_6_gram21_left_eq : splitChild? row17457Orientation.signs box17457_6_gram21_run32 0 0 0 5 (90930517513055) false = box17457_6_gram21_left := by decide +kernel

private def box17457_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram21_run32 0 0 0 5 (90930517513055) true).map Grid.toRows)
private def box17457_6_gram21_right : Option (Grid 12) := box17457_6_gram21_rightRows.map Grid.ofRows
private theorem box17457_6_gram21_right_eq : splitChild? row17457Orientation.signs box17457_6_gram21_run32 0 0 0 5 (90930517513055) true = box17457_6_gram21_right := by decide +kernel

private def box17457_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram21_left.bind (run row17457Orientation.signs 16 0x87b1879081307120908380539762706250627052605265907650925021505130))).map Grid.toRows)
private def box17457_6_gram22_run0 : Option (Grid 12) := box17457_6_gram22_run0Rows.map Grid.ofRows
private theorem box17457_6_gram22_run0_eq : (box17457_6_gram21_left.bind (run row17457Orientation.signs 16 0x87b1879081307120908380539762706250627052605265907650925021505130)) = box17457_6_gram22_run0 := by decide +kernel

private theorem box17457_6_gram22_run : box17457_6_gram21_left.bind (run row17457Orientation.signs 16 0x87b1879081307120908380539762706250627052605265907650925021505130) = box17457_6_gram22_run0 :=
  box17457_6_gram22_run0_eq

def box17457_6_gram22 : Tree 12 := .close 16 0x87b1879081307120908380539762706250627052605265907650925021505130
private theorem box17457_6_gram22_checked : box17457_6_gram22.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box17457_6_gram22_run (by decide +kernel)

private def box17457_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram21_right.bind (run row17457Orientation.signs 32 0xb086b0949453b6726052b642b981b281b081403143218690659064909180765081302130b287829590839253425391538053405387b2403143214250325021505130))).map Grid.toRows)
private def box17457_6_gram23_run0 : Option (Grid 12) := box17457_6_gram23_run0Rows.map Grid.ofRows
private theorem box17457_6_gram23_run0_eq : (box17457_6_gram21_right.bind (run row17457Orientation.signs 32 0xb086b0949453b6726052b642b981b281b081403143218690659064909180765081302130b287829590839253425391538053405387b2403143214250325021505130)) = box17457_6_gram23_run0 := by decide +kernel

private def box17457_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram23_run0.bind (run row17457Orientation.signs 1 0xb086))).map Grid.toRows)
private def box17457_6_gram23_run32 : Option (Grid 12) := box17457_6_gram23_run32Rows.map Grid.ofRows
private theorem box17457_6_gram23_run32_eq : (box17457_6_gram23_run0.bind (run row17457Orientation.signs 1 0xb086)) = box17457_6_gram23_run32 := by decide +kernel

private theorem box17457_6_gram23_run : box17457_6_gram21_right.bind (run row17457Orientation.signs 33 0xb086b0949453b6726052b642b981b281b081403143218690659064909180765081302130b287829590839253425391538053405387b2403143214250325021505130) = box17457_6_gram23_run32 :=
  run_from_eq row17457Orientation.signs 32 1 0xb086b0949453b6726052b642b981b281b081403143218690659064909180765081302130b287829590839253425391538053405387b2403143214250325021505130 box17457_6_gram23_run0_eq (box17457_6_gram23_run32_eq)

def box17457_6_gram23 : Tree 12 := .close 33 0xb086b0949453b6726052b642b981b281b081403143218690659064909180765081302130b287829590839253425391538053405387b2403143214250325021505130
private theorem box17457_6_gram23_checked : box17457_6_gram23.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box17457_6_gram23_run (by decide +kernel)

def box17457_6_gram21 : Tree 12 := .split 43 0xb287926592538762605240318690659043919180765021303210539880959853425390538053213032105398985321303210539898532130321053989853213053989853321053989853539886959853659021505130 0 5 (90930517513055) box17457_6_gram22 box17457_6_gram23
private theorem box17457_6_gram21_checked : box17457_6_gram21.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box17457_6_gram21_run box17457_6_gram21_left_eq box17457_6_gram21_right_eq box17457_6_gram22_checked box17457_6_gram23_checked

def box17457_6_gram19 : Tree 12 := .split 6 0x5398b9859853b54353989853 0 5 (68793954102994) box17457_6_gram20 box17457_6_gram21
private theorem box17457_6_gram19_checked : box17457_6_gram19.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box17457_6_gram19_run box17457_6_gram19_left_eq box17457_6_gram19_right_eq box17457_6_gram20_checked box17457_6_gram21_checked

def box17457_6_gram5 : Tree 12 := .split 1 0x7052 3 5 (-66641564686245) box17457_6_gram6 box17457_6_gram19
private theorem box17457_6_gram5_checked : box17457_6_gram5.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box17457_6_gram5_run box17457_6_gram5_left_eq box17457_6_gram5_right_eq box17457_6_gram6_checked box17457_6_gram19_checked

private def box17457_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram4_right.bind (run row17457Orientation.signs 7 0x403143104031431076a540956590))).map Grid.toRows)
private def box17457_6_gram24_run0 : Option (Grid 12) := box17457_6_gram24_run0Rows.map Grid.ofRows
private theorem box17457_6_gram24_run0_eq : (box17457_6_gram4_right.bind (run row17457Orientation.signs 7 0x403143104031431076a540956590)) = box17457_6_gram24_run0 := by decide +kernel

private theorem box17457_6_gram24_run : box17457_6_gram4_right.bind (run row17457Orientation.signs 7 0x403143104031431076a540956590) = box17457_6_gram24_run0 :=
  box17457_6_gram24_run0_eq

private def box17457_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram24_run0 0 0 3 5 (-66641564686245) false).map Grid.toRows)
private def box17457_6_gram24_left : Option (Grid 12) := box17457_6_gram24_leftRows.map Grid.ofRows
private theorem box17457_6_gram24_left_eq : splitChild? row17457Orientation.signs box17457_6_gram24_run0 0 0 3 5 (-66641564686245) false = box17457_6_gram24_left := by decide +kernel

private def box17457_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_6_gram24_run0 0 0 3 5 (-66641564686245) true).map Grid.toRows)
private def box17457_6_gram24_right : Option (Grid 12) := box17457_6_gram24_rightRows.map Grid.ofRows
private theorem box17457_6_gram24_right_eq : splitChild? row17457Orientation.signs box17457_6_gram24_run0 0 0 3 5 (-66641564686245) true = box17457_6_gram24_right := by decide +kernel

private def box17457_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram24_left.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a094ba91b981a960b985a094a1549853b543914390438132b3212150a9405340324091405140214051304310b28790435043a041403142504310a154504340315130431050434031431042534053))).map Grid.toRows)
private def box17457_6_gram25_run0 : Option (Grid 12) := box17457_6_gram25_run0Rows.map Grid.ofRows
private theorem box17457_6_gram25_run0_eq : (box17457_6_gram24_left.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a094ba91b981a960b985a094a1549853b543914390438132b3212150a9405340324091405140214051304310b28790435043a041403142504310a154504340315130431050434031431042534053)) = box17457_6_gram25_run0 := by decide +kernel

private def box17457_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram25_run0.bind (run row17457Orientation.signs 10 0xa096a9b4b9a4a094ba91b981a960b985a094a154))).map Grid.toRows)
private def box17457_6_gram25_run32 : Option (Grid 12) := box17457_6_gram25_run32Rows.map Grid.ofRows
private theorem box17457_6_gram25_run32_eq : (box17457_6_gram25_run0.bind (run row17457Orientation.signs 10 0xa096a9b4b9a4a094ba91b981a960b985a094a154)) = box17457_6_gram25_run32 := by decide +kernel

private theorem box17457_6_gram25_run : box17457_6_gram24_left.bind (run row17457Orientation.signs 42 0xa096a9b4b9a4a094ba91b981a960b985a094a1549853b543914390438132b3212150a9405340324091405140214051304310b28790435043a041403142504310a154504340315130431050434031431042534053) = box17457_6_gram25_run32 :=
  run_from_eq row17457Orientation.signs 32 10 0xa096a9b4b9a4a094ba91b981a960b985a094a1549853b543914390438132b3212150a9405340324091405140214051304310b28790435043a041403142504310a154504340315130431050434031431042534053 box17457_6_gram25_run0_eq (box17457_6_gram25_run32_eq)

def box17457_6_gram25 : Tree 12 := .close 42 0xa096a9b4b9a4a094ba91b981a960b985a094a1549853b543914390438132b3212150a9405340324091405140214051304310b28790435043a041403142504310a154504340315130431050434031431042534053
private theorem box17457_6_gram25_checked : box17457_6_gram25.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box17457_6_gram25_run (by decide +kernel)

private def box17457_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram24_right.bind (run row17457Orientation.signs 32 0xb18661a481939143a1826182b672b28186b0b690869064909180218021404310b287a29682959485a9b4a8b4b09481939853845392534253805340539143904387b2b672ba42b6428091b981b2819281b0814031649091802180324043105398b2879485819398538453425380534053914380914031849091804250431053985098985380534053914380914031918043105398b985985380534053b5434031431053989853914340314310))).map Grid.toRows)
private def box17457_6_gram26_run0 : Option (Grid 12) := box17457_6_gram26_run0Rows.map Grid.ofRows
private theorem box17457_6_gram26_run0_eq : (box17457_6_gram24_right.bind (run row17457Orientation.signs 32 0xb18661a481939143a1826182b672b28186b0b690869064909180218021404310b287a29682959485a9b4a8b4b09481939853845392534253805340539143904387b2b672ba42b6428091b981b2819281b0814031649091802180324043105398b2879485819398538453425380534053914380914031849091804250431053985098985380534053914380914031918043105398b985985380534053b5434031431053989853914340314310)) = box17457_6_gram26_run0 := by decide +kernel

private def box17457_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram26_run0.bind (run row17457Orientation.signs 32 0xb18661a481939143a1826182b672b28186b0b690869064909180218021404310b287a29682959485a9b4a8b4b09481939853845392534253805340539143904387b2b672ba42b6428091b981b2819281b0814031649091802180324043105398b28794858193985384534253))).map Grid.toRows)
private def box17457_6_gram26_run32 : Option (Grid 12) := box17457_6_gram26_run32Rows.map Grid.ofRows
private theorem box17457_6_gram26_run32_eq : (box17457_6_gram26_run0.bind (run row17457Orientation.signs 32 0xb18661a481939143a1826182b672b28186b0b690869064909180218021404310b287a29682959485a9b4a8b4b09481939853845392534253805340539143904387b2b672ba42b6428091b981b2819281b0814031649091802180324043105398b28794858193985384534253)) = box17457_6_gram26_run32 := by decide +kernel

private def box17457_6_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_6_gram26_run32.bind (run row17457Orientation.signs 22 0xb18661a481939143a1826182b672b28186b0b690869064909180218021404310b287a29682959485a9b4a8b4))).map Grid.toRows)
private def box17457_6_gram26_run64 : Option (Grid 12) := box17457_6_gram26_run64Rows.map Grid.ofRows
private theorem box17457_6_gram26_run64_eq : (box17457_6_gram26_run32.bind (run row17457Orientation.signs 22 0xb18661a481939143a1826182b672b28186b0b690869064909180218021404310b287a29682959485a9b4a8b4)) = box17457_6_gram26_run64 := by decide +kernel

private theorem box17457_6_gram26_run : box17457_6_gram24_right.bind (run row17457Orientation.signs 86 0xb18661a481939143a1826182b672b28186b0b690869064909180218021404310b287a29682959485a9b4a8b4b09481939853845392534253805340539143904387b2b672ba42b6428091b981b2819281b0814031649091802180324043105398b2879485819398538453425380534053914380914031849091804250431053985098985380534053914380914031918043105398b985985380534053b5434031431053989853914340314310) = box17457_6_gram26_run64 :=
  run_from_eq row17457Orientation.signs 32 54 0xb18661a481939143a1826182b672b28186b0b690869064909180218021404310b287a29682959485a9b4a8b4b09481939853845392534253805340539143904387b2b672ba42b6428091b981b2819281b0814031649091802180324043105398b2879485819398538453425380534053914380914031849091804250431053985098985380534053914380914031918043105398b985985380534053b5434031431053989853914340314310 box17457_6_gram26_run0_eq (run_from_eq row17457Orientation.signs 32 22 0xb18661a481939143a1826182b672b28186b0b690869064909180218021404310b287a29682959485a9b4a8b4b09481939853845392534253805340539143904387b2b672ba42b6428091b981b2819281b0814031649091802180324043105398b28794858193985384534253 box17457_6_gram26_run32_eq (box17457_6_gram26_run64_eq))

def box17457_6_gram26 : Tree 12 := .close 86 0xb18661a481939143a1826182b672b28186b0b690869064909180218021404310b287a29682959485a9b4a8b4b09481939853845392534253805340539143904387b2b672ba42b6428091b981b2819281b0814031649091802180324043105398b2879485819398538453425380534053914380914031849091804250431053985098985380534053914380914031918043105398b985985380534053b5434031431053989853914340314310
private theorem box17457_6_gram26_checked : box17457_6_gram26.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box17457_6_gram26_run (by decide +kernel)

def box17457_6_gram24 : Tree 12 := .split 7 0x403143104031431076a540956590 3 5 (-66641564686245) box17457_6_gram25 box17457_6_gram26
private theorem box17457_6_gram24_checked : box17457_6_gram24.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box17457_6_gram24_run box17457_6_gram24_left_eq box17457_6_gram24_right_eq box17457_6_gram25_checked box17457_6_gram26_checked

def box17457_6_gram4 : Tree 12 := .split 0 0x0 0 5 (113067080923116) box17457_6_gram5 box17457_6_gram24
private theorem box17457_6_gram4_checked : box17457_6_gram4.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box17457_6_gram4_run box17457_6_gram4_left_eq box17457_6_gram4_right_eq box17457_6_gram5_checked box17457_6_gram24_checked

def box17457_6_gram0 : Tree 12 := .split 0 0x0 3 5 (-113219021286511) box17457_6_gram1 box17457_6_gram4
private theorem box17457_6_gram0_checked : box17457_6_gram0.checkToFrom row17457Orientation.signs (fun _ => false) box17457_6_start = true :=
  Tree.checkToFrom_split_eq box17457_6_gram0_run box17457_6_gram0_left_eq box17457_6_gram0_right_eq box17457_6_gram1_checked box17457_6_gram4_checked

def box17457_6 : CoherenceTree 12 := .box box17457_6_gram0

theorem box17457_6_checked : box17457_6.withAngles row17457Pattern row17457Orientation.signs row17457Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17457Pattern) (s := row17457Orientation.signs) (cuts := row17457Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box17457_6_gram0)
    box17457_6_start_eq box17457_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
