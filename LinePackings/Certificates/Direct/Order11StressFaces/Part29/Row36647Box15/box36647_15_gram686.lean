module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram685_left.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box36647_15_gram686_run0 : Option (Grid 11) := box36647_15_gram686_run0Rows.map Grid.ofRows
private theorem box36647_15_gram686_run0_eq : (box36647_15_gram685_left.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_15_gram686_run0 := by decide +kernel

private theorem box36647_15_gram686_run : box36647_15_gram685_left.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_15_gram686_run0 :=
  box36647_15_gram686_run0_eq

private def box36647_15_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram686_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram686_left : Option (Grid 11) := box36647_15_gram686_leftRows.map Grid.ofRows
private theorem box36647_15_gram686_left_eq : splitChild? row36647Orientation.signs box36647_15_gram686_run0 0 0 4 5 (16915968338578) false = box36647_15_gram686_left := by decide +kernel

private def box36647_15_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram686_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram686_right : Option (Grid 11) := box36647_15_gram686_rightRows.map Grid.ofRows
private theorem box36647_15_gram686_right_eq : splitChild? row36647Orientation.signs box36647_15_gram686_run0 0 0 4 5 (16915968338578) true = box36647_15_gram686_right := by decide +kernel

private def box36647_15_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram686_left.bind (run row36647Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36647_15_gram687_run0 : Option (Grid 11) := box36647_15_gram687_run0Rows.map Grid.ofRows
private theorem box36647_15_gram687_run0_eq : (box36647_15_gram686_left.bind (run row36647Orientation.signs 1 0x5041)) = box36647_15_gram687_run0 := by decide +kernel

private theorem box36647_15_gram687_run : box36647_15_gram686_left.bind (run row36647Orientation.signs 1 0x5041) = box36647_15_gram687_run0 :=
  box36647_15_gram687_run0_eq

private def box36647_15_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram687_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram687_left : Option (Grid 11) := box36647_15_gram687_leftRows.map Grid.ofRows
private theorem box36647_15_gram687_left_eq : splitChild? row36647Orientation.signs box36647_15_gram687_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram687_left := by decide +kernel

private def box36647_15_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram687_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram687_right : Option (Grid 11) := box36647_15_gram687_rightRows.map Grid.ofRows
private theorem box36647_15_gram687_right_eq : splitChild? row36647Orientation.signs box36647_15_gram687_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram687_right := by decide +kernel

private def box36647_15_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram687_left.bind (run row36647Orientation.signs 5 0x43a882a6a46586949864))).map Grid.toRows)
private def box36647_15_gram688_run0 : Option (Grid 11) := box36647_15_gram688_run0Rows.map Grid.ofRows
private theorem box36647_15_gram688_run0_eq : (box36647_15_gram687_left.bind (run row36647Orientation.signs 5 0x43a882a6a46586949864)) = box36647_15_gram688_run0 := by decide +kernel

private theorem box36647_15_gram688_run : box36647_15_gram687_left.bind (run row36647Orientation.signs 5 0x43a882a6a46586949864) = box36647_15_gram688_run0 :=
  box36647_15_gram688_run0_eq

private def box36647_15_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram688_run0 0 0 5 6 (164259653656738) false).map Grid.toRows)
private def box36647_15_gram688_left : Option (Grid 11) := box36647_15_gram688_leftRows.map Grid.ofRows
private theorem box36647_15_gram688_left_eq : splitChild? row36647Orientation.signs box36647_15_gram688_run0 0 0 5 6 (164259653656738) false = box36647_15_gram688_left := by decide +kernel

private def box36647_15_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram688_run0 0 0 5 6 (164259653656738) true).map Grid.toRows)
private def box36647_15_gram688_right : Option (Grid 11) := box36647_15_gram688_rightRows.map Grid.ofRows
private theorem box36647_15_gram688_right_eq : splitChild? row36647Orientation.signs box36647_15_gram688_run0 0 0 5 6 (164259653656738) true = box36647_15_gram688_right := by decide +kernel

private def box36647_15_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram688_left.bind (run row36647Orientation.signs 8 0x806585a686a42154a465a2654265956450626052))).map Grid.toRows)
private def box36647_15_gram689_run0 : Option (Grid 11) := box36647_15_gram689_run0Rows.map Grid.ofRows
private theorem box36647_15_gram689_run0_eq : (box36647_15_gram688_left.bind (run row36647Orientation.signs 8 0x806585a686a42154a465a2654265956450626052)) = box36647_15_gram689_run0 := by decide +kernel

private def box36647_15_gram689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram689_run0.bind (run row36647Orientation.signs 2 0x806585a6))).map Grid.toRows)
private def box36647_15_gram689_run8 : Option (Grid 11) := box36647_15_gram689_run8Rows.map Grid.ofRows
private theorem box36647_15_gram689_run8_eq : (box36647_15_gram689_run0.bind (run row36647Orientation.signs 2 0x806585a6)) = box36647_15_gram689_run8 := by decide +kernel

private theorem box36647_15_gram689_run : box36647_15_gram688_left.bind (run row36647Orientation.signs 10 0x806585a686a42154a465a2654265956450626052) = box36647_15_gram689_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x806585a686a42154a465a2654265956450626052 box36647_15_gram689_run0_eq (box36647_15_gram689_run8_eq)

private def box36647_15_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram689_run8 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram689_left : Option (Grid 11) := box36647_15_gram689_leftRows.map Grid.ofRows
private theorem box36647_15_gram689_left_eq : splitChild? row36647Orientation.signs box36647_15_gram689_run8 0 0 4 5 (10776648116988) false = box36647_15_gram689_left := by decide +kernel

private def box36647_15_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram689_run8 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram689_right : Option (Grid 11) := box36647_15_gram689_rightRows.map Grid.ofRows
private theorem box36647_15_gram689_right_eq : splitChild? row36647Orientation.signs box36647_15_gram689_run8 0 0 4 5 (10776648116988) true = box36647_15_gram689_right := by decide +kernel

private def box36647_15_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram689_left.bind (run row36647Orientation.signs 8 0x425121a0a098a084a96498548054506260524052904185a6a4654265956486549154a05240525041))).map Grid.toRows)
private def box36647_15_gram690_run0 : Option (Grid 11) := box36647_15_gram690_run0Rows.map Grid.ofRows
private theorem box36647_15_gram690_run0_eq : (box36647_15_gram689_left.bind (run row36647Orientation.signs 8 0x425121a0a098a084a96498548054506260524052904185a6a4654265956486549154a05240525041)) = box36647_15_gram690_run0 := by decide +kernel

private def box36647_15_gram690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram690_run0.bind (run row36647Orientation.signs 8 0x425121a0a098a084a96498548054506260524052904185a6))).map Grid.toRows)
private def box36647_15_gram690_run8 : Option (Grid 11) := box36647_15_gram690_run8Rows.map Grid.ofRows
private theorem box36647_15_gram690_run8_eq : (box36647_15_gram690_run0.bind (run row36647Orientation.signs 8 0x425121a0a098a084a96498548054506260524052904185a6)) = box36647_15_gram690_run8 := by decide +kernel

private def box36647_15_gram690_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram690_run8.bind (run row36647Orientation.signs 4 0x425121a0a098a084))).map Grid.toRows)
private def box36647_15_gram690_run16 : Option (Grid 11) := box36647_15_gram690_run16Rows.map Grid.ofRows
private theorem box36647_15_gram690_run16_eq : (box36647_15_gram690_run8.bind (run row36647Orientation.signs 4 0x425121a0a098a084)) = box36647_15_gram690_run16 := by decide +kernel

private theorem box36647_15_gram690_run : box36647_15_gram689_left.bind (run row36647Orientation.signs 20 0x425121a0a098a084a96498548054506260524052904185a6a4654265956486549154a05240525041) = box36647_15_gram690_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x425121a0a098a084a96498548054506260524052904185a6a4654265956486549154a05240525041 box36647_15_gram690_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x425121a0a098a084a96498548054506260524052904185a6 box36647_15_gram690_run8_eq (box36647_15_gram690_run16_eq))

def box36647_15_gram690 : Tree 11 := .close 20 0x425121a0a098a084a96498548054506260524052904185a6a4654265956486549154a05240525041
private theorem box36647_15_gram690_checked : box36647_15_gram690.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram689_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram690_run (by decide +kernel)

private def box36647_15_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram689_right.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a3213160638463545342706143a85061a3213270316082a96384816498546152605270615061904185a6216586a46194a964635492549154715431207495a465426521656194956491546052405242515041))).map Grid.toRows)
private def box36647_15_gram691_run0 : Option (Grid 11) := box36647_15_gram691_run0Rows.map Grid.ofRows
private theorem box36647_15_gram691_run0_eq : (box36647_15_gram689_right.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a3213160638463545342706143a85061a3213270316082a96384816498546152605270615061904185a6216586a46194a964635492549154715431207495a465426521656194956491546052405242515041)) = box36647_15_gram691_run0 := by decide +kernel

private def box36647_15_gram691_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram691_run0.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a3213160638463545342706143a85061a3213270316082a96384816498546152605270615061904185a6216586a46194a964635492549154715431207495a4654265))).map Grid.toRows)
private def box36647_15_gram691_run8 : Option (Grid 11) := box36647_15_gram691_run8Rows.map Grid.ofRows
private theorem box36647_15_gram691_run8_eq : (box36647_15_gram691_run0.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a3213160638463545342706143a85061a3213270316082a96384816498546152605270615061904185a6216586a46194a964635492549154715431207495a4654265)) = box36647_15_gram691_run8 := by decide +kernel

private def box36647_15_gram691_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram691_run8.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a3213160638463545342706143a85061a3213270316082a96384816498546152605270615061904185a6216586a46194a964))).map Grid.toRows)
private def box36647_15_gram691_run16 : Option (Grid 11) := box36647_15_gram691_run16Rows.map Grid.ofRows
private theorem box36647_15_gram691_run16_eq : (box36647_15_gram691_run8.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a3213160638463545342706143a85061a3213270316082a96384816498546152605270615061904185a6216586a46194a964)) = box36647_15_gram691_run16 := by decide +kernel

private def box36647_15_gram691_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram691_run16.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a3213160638463545342706143a85061a3213270316082a963848164985461526052))).map Grid.toRows)
private def box36647_15_gram691_run24 : Option (Grid 11) := box36647_15_gram691_run24Rows.map Grid.ofRows
private theorem box36647_15_gram691_run24_eq : (box36647_15_gram691_run16.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a3213160638463545342706143a85061a3213270316082a963848164985461526052)) = box36647_15_gram691_run24 := by decide +kernel

private def box36647_15_gram691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram691_run24.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a3213160638463545342706143a85061a321))).map Grid.toRows)
private def box36647_15_gram691_run32 : Option (Grid 11) := box36647_15_gram691_run32Rows.map Grid.ofRows
private theorem box36647_15_gram691_run32_eq : (box36647_15_gram691_run24.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a3213160638463545342706143a85061a321)) = box36647_15_gram691_run32 := by decide +kernel

private def box36647_15_gram691_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram691_run32.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a321))).map Grid.toRows)
private def box36647_15_gram691_run40 : Option (Grid 11) := box36647_15_gram691_run40Rows.map Grid.ofRows
private theorem box36647_15_gram691_run40_eq : (box36647_15_gram691_run32.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a321)) = box36647_15_gram691_run40 := by decide +kernel

private def box36647_15_gram691_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram691_run40.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a32131608230635480545342))).map Grid.toRows)
private def box36647_15_gram691_run48 : Option (Grid 11) := box36647_15_gram691_run48Rows.map Grid.ofRows
private theorem box36647_15_gram691_run48_eq : (box36647_15_gram691_run40.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a32131608230635480545342)) = box36647_15_gram691_run48 := by decide +kernel

private def box36647_15_gram691_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram691_run48.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154))).map Grid.toRows)
private def box36647_15_gram691_run56 : Option (Grid 11) := box36647_15_gram691_run56Rows.map Grid.ofRows
private theorem box36647_15_gram691_run56_eq : (box36647_15_gram691_run48.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154)) = box36647_15_gram691_run56 := by decide +kernel

private def box36647_15_gram691_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram691_run56.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a48287428542))).map Grid.toRows)
private def box36647_15_gram691_run64 : Option (Grid 11) := box36647_15_gram691_run64Rows.map Grid.ofRows
private theorem box36647_15_gram691_run64_eq : (box36647_15_gram691_run56.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a48287428542)) = box36647_15_gram691_run64 := by decide +kernel

private def box36647_15_gram691_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram691_run64.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a68096))).map Grid.toRows)
private def box36647_15_gram691_run72 : Option (Grid 11) := box36647_15_gram691_run72Rows.map Grid.ofRows
private theorem box36647_15_gram691_run72_eq : (box36647_15_gram691_run64.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a68096)) = box36647_15_gram691_run72 := by decide +kernel

private def box36647_15_gram691_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram691_run72.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361))).map Grid.toRows)
private def box36647_15_gram691_run80 : Option (Grid 11) := box36647_15_gram691_run80Rows.map Grid.ofRows
private theorem box36647_15_gram691_run80_eq : (box36647_15_gram691_run72.bind (run row36647Orientation.signs 8 0x60a5a08350835362506260525042603263a132a1a381a361)) = box36647_15_gram691_run80 := by decide +kernel

private def box36647_15_gram691_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram691_run80.bind (run row36647Orientation.signs 4 0x60a5a08350835362))).map Grid.toRows)
private def box36647_15_gram691_run88 : Option (Grid 11) := box36647_15_gram691_run88Rows.map Grid.ofRows
private theorem box36647_15_gram691_run88_eq : (box36647_15_gram691_run80.bind (run row36647Orientation.signs 4 0x60a5a08350835362)) = box36647_15_gram691_run88 := by decide +kernel

private theorem box36647_15_gram691_run : box36647_15_gram689_right.bind (run row36647Orientation.signs 92 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a3213160638463545342706143a85061a3213270316082a96384816498546152605270615061904185a6216586a46194a964635492549154715431207495a465426521656194956491546052405242515041) = box36647_15_gram691_run88 :=
  run_from_eq row36647Orientation.signs 8 84 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a3213160638463545342706143a85061a3213270316082a96384816498546152605270615061904185a6216586a46194a964635492549154715431207495a465426521656194956491546052405242515041 box36647_15_gram691_run0_eq (run_from_eq row36647Orientation.signs 8 76 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a3213160638463545342706143a85061a3213270316082a96384816498546152605270615061904185a6216586a46194a964635492549154715431207495a4654265 box36647_15_gram691_run8_eq (run_from_eq row36647Orientation.signs 8 68 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a3213160638463545342706143a85061a3213270316082a96384816498546152605270615061904185a6216586a46194a964 box36647_15_gram691_run16_eq (run_from_eq row36647Orientation.signs 8 60 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a3213160638463545342706143a85061a3213270316082a963848164985461526052 box36647_15_gram691_run24_eq (run_from_eq row36647Orientation.signs 8 52 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a3213160638463545342706143a85061a321 box36647_15_gram691_run32_eq (run_from_eq row36647Orientation.signs 8 44 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a321 box36647_15_gram691_run40_eq (run_from_eq row36647Orientation.signs 8 36 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a32131608230635480545342 box36647_15_gram691_run48_eq (run_from_eq row36647Orientation.signs 8 28 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154 box36647_15_gram691_run56_eq (run_from_eq row36647Orientation.signs 8 20 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a48287428542 box36647_15_gram691_run64_eq (run_from_eq row36647Orientation.signs 8 12 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a68096 box36647_15_gram691_run72_eq (run_from_eq row36647Orientation.signs 8 4 0x60a5a08350835362506260525042603263a132a1a381a361 box36647_15_gram691_run80_eq (box36647_15_gram691_run88_eq)))))))))))

def box36647_15_gram691 : Tree 11 := .close 92 0x60a5a08350835362506260525042603263a132a1a381a361854132708160316042a885a682a6809686a5a384635481547083a4828742854253426381823043a885a6809686a58154854232a1a3213160823063548054534263a132a13270316043a8605263a1a3213160638463545342706143a85061a3213270316082a96384816498546152605270615061904185a6216586a46194a964635492549154715431207495a465426521656194956491546052405242515041
private theorem box36647_15_gram691_checked : box36647_15_gram691.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram689_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram691_run (by decide +kernel)

def box36647_15_gram689 : Tree 11 := .split 10 0x806585a686a42154a465a2654265956450626052 4 5 (10776648116988) box36647_15_gram690 box36647_15_gram691
private theorem box36647_15_gram689_checked : box36647_15_gram689.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram688_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram689_run box36647_15_gram689_left_eq box36647_15_gram689_right_eq box36647_15_gram690_checked box36647_15_gram691_checked

private def box36647_15_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram688_right.bind (run row36647Orientation.signs 8 0x9041405185a9a9649854915421545062a752605285a6a765a465a2654265956450626052))).map Grid.toRows)
private def box36647_15_gram692_run0 : Option (Grid 11) := box36647_15_gram692_run0Rows.map Grid.ofRows
private theorem box36647_15_gram692_run0_eq : (box36647_15_gram688_right.bind (run row36647Orientation.signs 8 0x9041405185a9a9649854915421545062a752605285a6a765a465a2654265956450626052)) = box36647_15_gram692_run0 := by decide +kernel

private def box36647_15_gram692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram692_run0.bind (run row36647Orientation.signs 8 0x9041405185a9a9649854915421545062a7526052))).map Grid.toRows)
private def box36647_15_gram692_run8 : Option (Grid 11) := box36647_15_gram692_run8Rows.map Grid.ofRows
private theorem box36647_15_gram692_run8_eq : (box36647_15_gram692_run0.bind (run row36647Orientation.signs 8 0x9041405185a9a9649854915421545062a7526052)) = box36647_15_gram692_run8 := by decide +kernel

private def box36647_15_gram692_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram692_run8.bind (run row36647Orientation.signs 2 0x90414051))).map Grid.toRows)
private def box36647_15_gram692_run16 : Option (Grid 11) := box36647_15_gram692_run16Rows.map Grid.ofRows
private theorem box36647_15_gram692_run16_eq : (box36647_15_gram692_run8.bind (run row36647Orientation.signs 2 0x90414051)) = box36647_15_gram692_run16 := by decide +kernel

private theorem box36647_15_gram692_run : box36647_15_gram688_right.bind (run row36647Orientation.signs 18 0x9041405185a9a9649854915421545062a752605285a6a765a465a2654265956450626052) = box36647_15_gram692_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x9041405185a9a9649854915421545062a752605285a6a765a465a2654265956450626052 box36647_15_gram692_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x9041405185a9a9649854915421545062a7526052 box36647_15_gram692_run8_eq (box36647_15_gram692_run16_eq))

private def box36647_15_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram692_run16 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram692_left : Option (Grid 11) := box36647_15_gram692_leftRows.map Grid.ofRows
private theorem box36647_15_gram692_left_eq : splitChild? row36647Orientation.signs box36647_15_gram692_run16 0 0 4 5 (10776648116988) false = box36647_15_gram692_left := by decide +kernel

private def box36647_15_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram692_run16 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram692_right : Option (Grid 11) := box36647_15_gram692_rightRows.map Grid.ofRows
private theorem box36647_15_gram692_right_eq : splitChild? row36647Orientation.signs box36647_15_gram692_run16 0 0 4 5 (10776648116988) true = box36647_15_gram692_right := by decide +kernel

private def box36647_15_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram692_left.bind (run row36647Orientation.signs 8 0x72a0a720a210a09898548054a0837083a061a321327087603160632086a5638443828742854270619041821085a982a986a46194a9649154815471542154805450626052405285a974958095a465426595649854a05274515041))).map Grid.toRows)
private def box36647_15_gram693_run0 : Option (Grid 11) := box36647_15_gram693_run0Rows.map Grid.ofRows
private theorem box36647_15_gram693_run0_eq : (box36647_15_gram692_left.bind (run row36647Orientation.signs 8 0x72a0a720a210a09898548054a0837083a061a321327087603160632086a5638443828742854270619041821085a982a986a46194a9649154815471542154805450626052405285a974958095a465426595649854a05274515041)) = box36647_15_gram693_run0 := by decide +kernel

private def box36647_15_gram693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram693_run0.bind (run row36647Orientation.signs 8 0x72a0a720a210a09898548054a0837083a061a321327087603160632086a5638443828742854270619041821085a982a986a46194a9649154815471542154805450626052405285a97495))).map Grid.toRows)
private def box36647_15_gram693_run8 : Option (Grid 11) := box36647_15_gram693_run8Rows.map Grid.ofRows
private theorem box36647_15_gram693_run8_eq : (box36647_15_gram693_run0.bind (run row36647Orientation.signs 8 0x72a0a720a210a09898548054a0837083a061a321327087603160632086a5638443828742854270619041821085a982a986a46194a9649154815471542154805450626052405285a97495)) = box36647_15_gram693_run8 := by decide +kernel

private def box36647_15_gram693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram693_run8.bind (run row36647Orientation.signs 8 0x72a0a720a210a09898548054a0837083a061a321327087603160632086a5638443828742854270619041821085a982a986a46194a96491548154))).map Grid.toRows)
private def box36647_15_gram693_run16 : Option (Grid 11) := box36647_15_gram693_run16Rows.map Grid.ofRows
private theorem box36647_15_gram693_run16_eq : (box36647_15_gram693_run8.bind (run row36647Orientation.signs 8 0x72a0a720a210a09898548054a0837083a061a321327087603160632086a5638443828742854270619041821085a982a986a46194a96491548154)) = box36647_15_gram693_run16 := by decide +kernel

private def box36647_15_gram693_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram693_run16.bind (run row36647Orientation.signs 8 0x72a0a720a210a09898548054a0837083a061a321327087603160632086a5638443828742854270619041))).map Grid.toRows)
private def box36647_15_gram693_run24 : Option (Grid 11) := box36647_15_gram693_run24Rows.map Grid.ofRows
private theorem box36647_15_gram693_run24_eq : (box36647_15_gram693_run16.bind (run row36647Orientation.signs 8 0x72a0a720a210a09898548054a0837083a061a321327087603160632086a5638443828742854270619041)) = box36647_15_gram693_run24 := by decide +kernel

private def box36647_15_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram693_run24.bind (run row36647Orientation.signs 8 0x72a0a720a210a09898548054a0837083a061a321327087603160))).map Grid.toRows)
private def box36647_15_gram693_run32 : Option (Grid 11) := box36647_15_gram693_run32Rows.map Grid.ofRows
private theorem box36647_15_gram693_run32_eq : (box36647_15_gram693_run24.bind (run row36647Orientation.signs 8 0x72a0a720a210a09898548054a0837083a061a321327087603160)) = box36647_15_gram693_run32 := by decide +kernel

private def box36647_15_gram693_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram693_run32.bind (run row36647Orientation.signs 5 0x72a0a720a210a0989854))).map Grid.toRows)
private def box36647_15_gram693_run40 : Option (Grid 11) := box36647_15_gram693_run40Rows.map Grid.ofRows
private theorem box36647_15_gram693_run40_eq : (box36647_15_gram693_run32.bind (run row36647Orientation.signs 5 0x72a0a720a210a0989854)) = box36647_15_gram693_run40 := by decide +kernel

private theorem box36647_15_gram693_run : box36647_15_gram692_left.bind (run row36647Orientation.signs 45 0x72a0a720a210a09898548054a0837083a061a321327087603160632086a5638443828742854270619041821085a982a986a46194a9649154815471542154805450626052405285a974958095a465426595649854a05274515041) = box36647_15_gram693_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x72a0a720a210a09898548054a0837083a061a321327087603160632086a5638443828742854270619041821085a982a986a46194a9649154815471542154805450626052405285a974958095a465426595649854a05274515041 box36647_15_gram693_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x72a0a720a210a09898548054a0837083a061a321327087603160632086a5638443828742854270619041821085a982a986a46194a9649154815471542154805450626052405285a97495 box36647_15_gram693_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x72a0a720a210a09898548054a0837083a061a321327087603160632086a5638443828742854270619041821085a982a986a46194a96491548154 box36647_15_gram693_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x72a0a720a210a09898548054a0837083a061a321327087603160632086a5638443828742854270619041 box36647_15_gram693_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x72a0a720a210a09898548054a0837083a061a321327087603160 box36647_15_gram693_run32_eq (box36647_15_gram693_run40_eq)))))

def box36647_15_gram693 : Tree 11 := .close 45 0x72a0a720a210a09898548054a0837083a061a321327087603160632086a5638443828742854270619041821085a982a986a46194a9649154815471542154805450626052405285a974958095a465426595649854a05274515041
private theorem box36647_15_gram693_checked : box36647_15_gram693.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram692_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram693_run (by decide +kernel)

private def box36647_15_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram692_right.bind (run row36647Orientation.signs 8 0x805485a9a9648095a46595649854915481545062605242515041))).map Grid.toRows)
private def box36647_15_gram694_run0 : Option (Grid 11) := box36647_15_gram694_run0Rows.map Grid.ofRows
private theorem box36647_15_gram694_run0_eq : (box36647_15_gram692_right.bind (run row36647Orientation.signs 8 0x805485a9a9648095a46595649854915481545062605242515041)) = box36647_15_gram694_run0 := by decide +kernel

private def box36647_15_gram694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram694_run0.bind (run row36647Orientation.signs 5 0x805485a9a9648095a465))).map Grid.toRows)
private def box36647_15_gram694_run8 : Option (Grid 11) := box36647_15_gram694_run8Rows.map Grid.ofRows
private theorem box36647_15_gram694_run8_eq : (box36647_15_gram694_run0.bind (run row36647Orientation.signs 5 0x805485a9a9648095a465)) = box36647_15_gram694_run8 := by decide +kernel

private theorem box36647_15_gram694_run : box36647_15_gram692_right.bind (run row36647Orientation.signs 13 0x805485a9a9648095a46595649854915481545062605242515041) = box36647_15_gram694_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x805485a9a9648095a46595649854915481545062605242515041 box36647_15_gram694_run0_eq (box36647_15_gram694_run8_eq)

private def box36647_15_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram694_run8 0 0 4 6 (-170398973878328) false).map Grid.toRows)
private def box36647_15_gram694_left : Option (Grid 11) := box36647_15_gram694_leftRows.map Grid.ofRows
private theorem box36647_15_gram694_left_eq : splitChild? row36647Orientation.signs box36647_15_gram694_run8 0 0 4 6 (-170398973878328) false = box36647_15_gram694_left := by decide +kernel

private def box36647_15_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram694_run8 0 0 4 6 (-170398973878328) true).map Grid.toRows)
private def box36647_15_gram694_right : Option (Grid 11) := box36647_15_gram694_rightRows.map Grid.ofRows
private theorem box36647_15_gram694_right_eq : splitChild? row36647Orientation.signs box36647_15_gram694_run8 0 0 4 6 (-170398973878328) true = box36647_15_gram694_right := by decide +kernel

private def box36647_15_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram694_left.bind (run row36647Orientation.signs 8 0x84a2a482821082a9819580959854915481548542821085a981a94265a9649564))).map Grid.toRows)
private def box36647_15_gram695_run0 : Option (Grid 11) := box36647_15_gram695_run0Rows.map Grid.ofRows
private theorem box36647_15_gram695_run0_eq : (box36647_15_gram694_left.bind (run row36647Orientation.signs 8 0x84a2a482821082a9819580959854915481548542821085a981a94265a9649564)) = box36647_15_gram695_run0 := by decide +kernel

private def box36647_15_gram695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram695_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a98195809598549154))).map Grid.toRows)
private def box36647_15_gram695_run8 : Option (Grid 11) := box36647_15_gram695_run8Rows.map Grid.ofRows
private theorem box36647_15_gram695_run8_eq : (box36647_15_gram695_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a98195809598549154)) = box36647_15_gram695_run8 := by decide +kernel

private theorem box36647_15_gram695_run : box36647_15_gram694_left.bind (run row36647Orientation.signs 16 0x84a2a482821082a9819580959854915481548542821085a981a94265a9649564) = box36647_15_gram695_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x84a2a482821082a9819580959854915481548542821085a981a94265a9649564 box36647_15_gram695_run0_eq (box36647_15_gram695_run8_eq)

def box36647_15_gram695 : Tree 11 := .close 16 0x84a2a482821082a9819580959854915481548542821085a981a94265a9649564
private theorem box36647_15_gram695_checked : box36647_15_gram695.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram694_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram695_run (by decide +kernel)

private def box36647_15_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram694_right.bind (run row36647Orientation.signs 8 0x84a2a482821082a980952165819461949854925491548154905440528542821085a982a981a94265a9649564))).map Grid.toRows)
private def box36647_15_gram696_run0 : Option (Grid 11) := box36647_15_gram696_run0Rows.map Grid.ofRows
private theorem box36647_15_gram696_run0_eq : (box36647_15_gram694_right.bind (run row36647Orientation.signs 8 0x84a2a482821082a980952165819461949854925491548154905440528542821085a982a981a94265a9649564)) = box36647_15_gram696_run0 := by decide +kernel

private def box36647_15_gram696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram696_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a98095216581946194985492549154815490544052))).map Grid.toRows)
private def box36647_15_gram696_run8 : Option (Grid 11) := box36647_15_gram696_run8Rows.map Grid.ofRows
private theorem box36647_15_gram696_run8_eq : (box36647_15_gram696_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a98095216581946194985492549154815490544052)) = box36647_15_gram696_run8 := by decide +kernel

private def box36647_15_gram696_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram696_run8.bind (run row36647Orientation.signs 6 0x84a2a482821082a980952165))).map Grid.toRows)
private def box36647_15_gram696_run16 : Option (Grid 11) := box36647_15_gram696_run16Rows.map Grid.ofRows
private theorem box36647_15_gram696_run16_eq : (box36647_15_gram696_run8.bind (run row36647Orientation.signs 6 0x84a2a482821082a980952165)) = box36647_15_gram696_run16 := by decide +kernel

private theorem box36647_15_gram696_run : box36647_15_gram694_right.bind (run row36647Orientation.signs 22 0x84a2a482821082a980952165819461949854925491548154905440528542821085a982a981a94265a9649564) = box36647_15_gram696_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x84a2a482821082a980952165819461949854925491548154905440528542821085a982a981a94265a9649564 box36647_15_gram696_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x84a2a482821082a98095216581946194985492549154815490544052 box36647_15_gram696_run8_eq (box36647_15_gram696_run16_eq))

def box36647_15_gram696 : Tree 11 := .close 22 0x84a2a482821082a980952165819461949854925491548154905440528542821085a982a981a94265a9649564
private theorem box36647_15_gram696_checked : box36647_15_gram696.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram694_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram696_run (by decide +kernel)

def box36647_15_gram694 : Tree 11 := .split 13 0x805485a9a9648095a46595649854915481545062605242515041 4 6 (-170398973878328) box36647_15_gram695 box36647_15_gram696
private theorem box36647_15_gram694_checked : box36647_15_gram694.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram692_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram694_run box36647_15_gram694_left_eq box36647_15_gram694_right_eq box36647_15_gram695_checked box36647_15_gram696_checked

def box36647_15_gram692 : Tree 11 := .split 18 0x9041405185a9a9649854915421545062a752605285a6a765a465a2654265956450626052 4 5 (10776648116988) box36647_15_gram693 box36647_15_gram694
private theorem box36647_15_gram692_checked : box36647_15_gram692.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram688_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram692_run box36647_15_gram692_left_eq box36647_15_gram692_right_eq box36647_15_gram693_checked box36647_15_gram694_checked

def box36647_15_gram688 : Tree 11 := .split 5 0x43a882a6a46586949864 5 6 (164259653656738) box36647_15_gram689 box36647_15_gram692
private theorem box36647_15_gram688_checked : box36647_15_gram688.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram687_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram688_run box36647_15_gram688_left_eq box36647_15_gram688_right_eq box36647_15_gram689_checked box36647_15_gram692_checked

private def box36647_15_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram687_right.bind (run row36647Orientation.signs 6 0x215443a882a6a46542659864))).map Grid.toRows)
private def box36647_15_gram697_run0 : Option (Grid 11) := box36647_15_gram697_run0Rows.map Grid.ofRows
private theorem box36647_15_gram697_run0_eq : (box36647_15_gram687_right.bind (run row36647Orientation.signs 6 0x215443a882a6a46542659864)) = box36647_15_gram697_run0 := by decide +kernel

private theorem box36647_15_gram697_run : box36647_15_gram687_right.bind (run row36647Orientation.signs 6 0x215443a882a6a46542659864) = box36647_15_gram697_run0 :=
  box36647_15_gram697_run0_eq

private def box36647_15_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram697_run0 0 0 5 6 (164259653656738) false).map Grid.toRows)
private def box36647_15_gram697_left : Option (Grid 11) := box36647_15_gram697_leftRows.map Grid.ofRows
private theorem box36647_15_gram697_left_eq : splitChild? row36647Orientation.signs box36647_15_gram697_run0 0 0 5 6 (164259653656738) false = box36647_15_gram697_left := by decide +kernel

private def box36647_15_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram697_run0 0 0 5 6 (164259653656738) true).map Grid.toRows)
private def box36647_15_gram697_right : Option (Grid 11) := box36647_15_gram697_rightRows.map Grid.ofRows
private theorem box36647_15_gram697_right_eq : splitChild? row36647Orientation.signs box36647_15_gram697_run0 0 0 5 6 (164259653656738) true = box36647_15_gram697_right := by decide +kernel

private def box36647_15_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram697_left.bind (run row36647Orientation.signs 8 0x63849864904186a491544051a465a265426595645062))).map Grid.toRows)
private def box36647_15_gram698_run0 : Option (Grid 11) := box36647_15_gram698_run0Rows.map Grid.ofRows
private theorem box36647_15_gram698_run0_eq : (box36647_15_gram697_left.bind (run row36647Orientation.signs 8 0x63849864904186a491544051a465a265426595645062)) = box36647_15_gram698_run0 := by decide +kernel

private def box36647_15_gram698_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram698_run0.bind (run row36647Orientation.signs 3 0x638498649041))).map Grid.toRows)
private def box36647_15_gram698_run8 : Option (Grid 11) := box36647_15_gram698_run8Rows.map Grid.ofRows
private theorem box36647_15_gram698_run8_eq : (box36647_15_gram698_run0.bind (run row36647Orientation.signs 3 0x638498649041)) = box36647_15_gram698_run8 := by decide +kernel

private theorem box36647_15_gram698_run : box36647_15_gram697_left.bind (run row36647Orientation.signs 11 0x63849864904186a491544051a465a265426595645062) = box36647_15_gram698_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x63849864904186a491544051a465a265426595645062 box36647_15_gram698_run0_eq (box36647_15_gram698_run8_eq)

private def box36647_15_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram698_run8 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram698_left : Option (Grid 11) := box36647_15_gram698_leftRows.map Grid.ofRows
private theorem box36647_15_gram698_left_eq : splitChild? row36647Orientation.signs box36647_15_gram698_run8 0 0 4 5 (10776648116988) false = box36647_15_gram698_left := by decide +kernel

private def box36647_15_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram698_run8 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram698_right : Option (Grid 11) := box36647_15_gram698_rightRows.map Grid.ofRows
private theorem box36647_15_gram698_right_eq : splitChild? row36647Orientation.signs box36647_15_gram698_run8 0 0 4 5 (10776648116988) true = box36647_15_gram698_right := by decide +kernel

private def box36647_15_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram698_left.bind (run row36647Orientation.signs 8 0x425121a0a0988096a084a964a1549054a05260524052504242108096a465426595645062605240525041))).map Grid.toRows)
private def box36647_15_gram699_run0 : Option (Grid 11) := box36647_15_gram699_run0Rows.map Grid.ofRows
private theorem box36647_15_gram699_run0_eq : (box36647_15_gram698_left.bind (run row36647Orientation.signs 8 0x425121a0a0988096a084a964a1549054a05260524052504242108096a465426595645062605240525041)) = box36647_15_gram699_run0 := by decide +kernel

private def box36647_15_gram699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram699_run0.bind (run row36647Orientation.signs 8 0x425121a0a0988096a084a964a1549054a0526052405250424210))).map Grid.toRows)
private def box36647_15_gram699_run8 : Option (Grid 11) := box36647_15_gram699_run8Rows.map Grid.ofRows
private theorem box36647_15_gram699_run8_eq : (box36647_15_gram699_run0.bind (run row36647Orientation.signs 8 0x425121a0a0988096a084a964a1549054a0526052405250424210)) = box36647_15_gram699_run8 := by decide +kernel

private def box36647_15_gram699_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram699_run8.bind (run row36647Orientation.signs 5 0x425121a0a0988096a084))).map Grid.toRows)
private def box36647_15_gram699_run16 : Option (Grid 11) := box36647_15_gram699_run16Rows.map Grid.ofRows
private theorem box36647_15_gram699_run16_eq : (box36647_15_gram699_run8.bind (run row36647Orientation.signs 5 0x425121a0a0988096a084)) = box36647_15_gram699_run16 := by decide +kernel

private theorem box36647_15_gram699_run : box36647_15_gram698_left.bind (run row36647Orientation.signs 21 0x425121a0a0988096a084a964a1549054a05260524052504242108096a465426595645062605240525041) = box36647_15_gram699_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x425121a0a0988096a084a964a1549054a05260524052504242108096a465426595645062605240525041 box36647_15_gram699_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x425121a0a0988096a084a964a1549054a0526052405250424210 box36647_15_gram699_run8_eq (box36647_15_gram699_run16_eq))

def box36647_15_gram699 : Tree 11 := .close 21 0x425121a0a0988096a084a964a1549054a05260524052504242108096a465426595645062605240525041
private theorem box36647_15_gram699_checked : box36647_15_gram699.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram698_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram699_run (by decide +kernel)

private def box36647_15_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram698_right.bind (run row36647Orientation.signs 8 0xa210a0988096986421549054a083a06140619041a321402131606320861032108096a1652165a96481649154615461526052405250429041316063203120426521656194956491548154a052605242515041))).map Grid.toRows)
private def box36647_15_gram700_run0 : Option (Grid 11) := box36647_15_gram700_run0Rows.map Grid.ofRows
private theorem box36647_15_gram700_run0_eq : (box36647_15_gram698_right.bind (run row36647Orientation.signs 8 0xa210a0988096986421549054a083a06140619041a321402131606320861032108096a1652165a96481649154615461526052405250429041316063203120426521656194956491548154a052605242515041)) = box36647_15_gram700_run0 := by decide +kernel

private def box36647_15_gram700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram700_run0.bind (run row36647Orientation.signs 8 0xa210a0988096986421549054a083a06140619041a321402131606320861032108096a1652165a9648164915461546152605240525042904131606320312042652165))).map Grid.toRows)
private def box36647_15_gram700_run8 : Option (Grid 11) := box36647_15_gram700_run8Rows.map Grid.ofRows
private theorem box36647_15_gram700_run8_eq : (box36647_15_gram700_run0.bind (run row36647Orientation.signs 8 0xa210a0988096986421549054a083a06140619041a321402131606320861032108096a1652165a9648164915461546152605240525042904131606320312042652165)) = box36647_15_gram700_run8 := by decide +kernel

private def box36647_15_gram700_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram700_run8.bind (run row36647Orientation.signs 8 0xa210a0988096986421549054a083a06140619041a321402131606320861032108096a1652165a96481649154615461526052))).map Grid.toRows)
private def box36647_15_gram700_run16 : Option (Grid 11) := box36647_15_gram700_run16Rows.map Grid.ofRows
private theorem box36647_15_gram700_run16_eq : (box36647_15_gram700_run8.bind (run row36647Orientation.signs 8 0xa210a0988096986421549054a083a06140619041a321402131606320861032108096a1652165a96481649154615461526052)) = box36647_15_gram700_run16 := by decide +kernel

private def box36647_15_gram700_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram700_run16.bind (run row36647Orientation.signs 8 0xa210a0988096986421549054a083a06140619041a321402131606320861032108096))).map Grid.toRows)
private def box36647_15_gram700_run24 : Option (Grid 11) := box36647_15_gram700_run24Rows.map Grid.ofRows
private theorem box36647_15_gram700_run24_eq : (box36647_15_gram700_run16.bind (run row36647Orientation.signs 8 0xa210a0988096986421549054a083a06140619041a321402131606320861032108096)) = box36647_15_gram700_run24 := by decide +kernel

private def box36647_15_gram700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram700_run24.bind (run row36647Orientation.signs 8 0xa210a0988096986421549054a083a0614061))).map Grid.toRows)
private def box36647_15_gram700_run32 : Option (Grid 11) := box36647_15_gram700_run32Rows.map Grid.ofRows
private theorem box36647_15_gram700_run32_eq : (box36647_15_gram700_run24.bind (run row36647Orientation.signs 8 0xa210a0988096986421549054a083a0614061)) = box36647_15_gram700_run32 := by decide +kernel

private def box36647_15_gram700_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram700_run32.bind (run row36647Orientation.signs 1 0xa210))).map Grid.toRows)
private def box36647_15_gram700_run40 : Option (Grid 11) := box36647_15_gram700_run40Rows.map Grid.ofRows
private theorem box36647_15_gram700_run40_eq : (box36647_15_gram700_run32.bind (run row36647Orientation.signs 1 0xa210)) = box36647_15_gram700_run40 := by decide +kernel

private theorem box36647_15_gram700_run : box36647_15_gram698_right.bind (run row36647Orientation.signs 41 0xa210a0988096986421549054a083a06140619041a321402131606320861032108096a1652165a96481649154615461526052405250429041316063203120426521656194956491548154a052605242515041) = box36647_15_gram700_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0xa210a0988096986421549054a083a06140619041a321402131606320861032108096a1652165a96481649154615461526052405250429041316063203120426521656194956491548154a052605242515041 box36647_15_gram700_run0_eq (run_from_eq row36647Orientation.signs 8 25 0xa210a0988096986421549054a083a06140619041a321402131606320861032108096a1652165a9648164915461546152605240525042904131606320312042652165 box36647_15_gram700_run8_eq (run_from_eq row36647Orientation.signs 8 17 0xa210a0988096986421549054a083a06140619041a321402131606320861032108096a1652165a96481649154615461526052 box36647_15_gram700_run16_eq (run_from_eq row36647Orientation.signs 8 9 0xa210a0988096986421549054a083a06140619041a321402131606320861032108096 box36647_15_gram700_run24_eq (run_from_eq row36647Orientation.signs 8 1 0xa210a0988096986421549054a083a0614061 box36647_15_gram700_run32_eq (box36647_15_gram700_run40_eq)))))

def box36647_15_gram700 : Tree 11 := .close 41 0xa210a0988096986421549054a083a06140619041a321402131606320861032108096a1652165a96481649154615461526052405250429041316063203120426521656194956491548154a052605242515041
private theorem box36647_15_gram700_checked : box36647_15_gram700.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram698_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram700_run (by decide +kernel)

def box36647_15_gram698 : Tree 11 := .split 11 0x63849864904186a491544051a465a265426595645062 4 5 (10776648116988) box36647_15_gram699 box36647_15_gram700
private theorem box36647_15_gram698_checked : box36647_15_gram698.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram697_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram698_run box36647_15_gram698_left_eq box36647_15_gram698_right_eq box36647_15_gram699_checked box36647_15_gram700_checked

private def box36647_15_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram697_right.bind (run row36647Orientation.signs 8 0x638450626152904185a686a4a96491544051a465a26542659564637276526052))).map Grid.toRows)
private def box36647_15_gram701_run0 : Option (Grid 11) := box36647_15_gram701_run0Rows.map Grid.ofRows
private theorem box36647_15_gram701_run0_eq : (box36647_15_gram697_right.bind (run row36647Orientation.signs 8 0x638450626152904185a686a4a96491544051a465a26542659564637276526052)) = box36647_15_gram701_run0 := by decide +kernel

private def box36647_15_gram701_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram701_run0.bind (run row36647Orientation.signs 8 0x638450626152904185a686a4a9649154))).map Grid.toRows)
private def box36647_15_gram701_run8 : Option (Grid 11) := box36647_15_gram701_run8Rows.map Grid.ofRows
private theorem box36647_15_gram701_run8_eq : (box36647_15_gram701_run0.bind (run row36647Orientation.signs 8 0x638450626152904185a686a4a9649154)) = box36647_15_gram701_run8 := by decide +kernel

private theorem box36647_15_gram701_run : box36647_15_gram697_right.bind (run row36647Orientation.signs 16 0x638450626152904185a686a4a96491544051a465a26542659564637276526052) = box36647_15_gram701_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x638450626152904185a686a4a96491544051a465a26542659564637276526052 box36647_15_gram701_run0_eq (box36647_15_gram701_run8_eq)

private def box36647_15_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram701_run8 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram701_left : Option (Grid 11) := box36647_15_gram701_leftRows.map Grid.ofRows
private theorem box36647_15_gram701_left_eq : splitChild? row36647Orientation.signs box36647_15_gram701_run8 0 0 4 5 (10776648116988) false = box36647_15_gram701_left := by decide +kernel

private def box36647_15_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram701_run8 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram701_right : Option (Grid 11) := box36647_15_gram701_rightRows.map Grid.ofRows
private theorem box36647_15_gram701_right_eq : splitChild? row36647Orientation.signs box36647_15_gram701_run8 0 0 4 5 (10776648116988) true = box36647_15_gram701_right := by decide +kernel

private def box36647_15_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram701_left.bind (run row36647Orientation.signs 8 0x65a0a098a065a084a96498549054805440525042421085a98096a46542659564985490545062605240525041))).map Grid.toRows)
private def box36647_15_gram702_run0 : Option (Grid 11) := box36647_15_gram702_run0Rows.map Grid.ofRows
private theorem box36647_15_gram702_run0_eq : (box36647_15_gram701_left.bind (run row36647Orientation.signs 8 0x65a0a098a065a084a96498549054805440525042421085a98096a46542659564985490545062605240525041)) = box36647_15_gram702_run0 := by decide +kernel

private def box36647_15_gram702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram702_run0.bind (run row36647Orientation.signs 8 0x65a0a098a065a084a96498549054805440525042421085a98096a465))).map Grid.toRows)
private def box36647_15_gram702_run8 : Option (Grid 11) := box36647_15_gram702_run8Rows.map Grid.ofRows
private theorem box36647_15_gram702_run8_eq : (box36647_15_gram702_run0.bind (run row36647Orientation.signs 8 0x65a0a098a065a084a96498549054805440525042421085a98096a465)) = box36647_15_gram702_run8 := by decide +kernel

private def box36647_15_gram702_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram702_run8.bind (run row36647Orientation.signs 6 0x65a0a098a065a084a9649854))).map Grid.toRows)
private def box36647_15_gram702_run16 : Option (Grid 11) := box36647_15_gram702_run16Rows.map Grid.ofRows
private theorem box36647_15_gram702_run16_eq : (box36647_15_gram702_run8.bind (run row36647Orientation.signs 6 0x65a0a098a065a084a9649854)) = box36647_15_gram702_run16 := by decide +kernel

private theorem box36647_15_gram702_run : box36647_15_gram701_left.bind (run row36647Orientation.signs 22 0x65a0a098a065a084a96498549054805440525042421085a98096a46542659564985490545062605240525041) = box36647_15_gram702_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x65a0a098a065a084a96498549054805440525042421085a98096a46542659564985490545062605240525041 box36647_15_gram702_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x65a0a098a065a084a96498549054805440525042421085a98096a465 box36647_15_gram702_run8_eq (box36647_15_gram702_run16_eq))

def box36647_15_gram702 : Tree 11 := .close 22 0x65a0a098a065a084a96498549054805440525042421085a98096a46542659564985490545062605240525041
private theorem box36647_15_gram702_checked : box36647_15_gram702.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram701_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram702_run (by decide +kernel)

private def box36647_15_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram701_right.bind (run row36647Orientation.signs 8 0xa482823032a1327031606384635453427061327082a943a8216586a46194a96498549254915480546152605250427061a3213160312085a98096a4654265216561949564985491547154905460524052504242515041))).map Grid.toRows)
private def box36647_15_gram703_run0 : Option (Grid 11) := box36647_15_gram703_run0Rows.map Grid.ofRows
private theorem box36647_15_gram703_run0_eq : (box36647_15_gram701_right.bind (run row36647Orientation.signs 8 0xa482823032a1327031606384635453427061327082a943a8216586a46194a96498549254915480546152605250427061a3213160312085a98096a4654265216561949564985491547154905460524052504242515041)) = box36647_15_gram703_run0 := by decide +kernel

private def box36647_15_gram703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram703_run0.bind (run row36647Orientation.signs 8 0xa482823032a1327031606384635453427061327082a943a8216586a46194a96498549254915480546152605250427061a3213160312085a98096a46542652165619495649854))).map Grid.toRows)
private def box36647_15_gram703_run8 : Option (Grid 11) := box36647_15_gram703_run8Rows.map Grid.ofRows
private theorem box36647_15_gram703_run8_eq : (box36647_15_gram703_run0.bind (run row36647Orientation.signs 8 0xa482823032a1327031606384635453427061327082a943a8216586a46194a96498549254915480546152605250427061a3213160312085a98096a46542652165619495649854)) = box36647_15_gram703_run8 := by decide +kernel

private def box36647_15_gram703_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram703_run8.bind (run row36647Orientation.signs 8 0xa482823032a1327031606384635453427061327082a943a8216586a46194a96498549254915480546152605250427061a32131603120))).map Grid.toRows)
private def box36647_15_gram703_run16 : Option (Grid 11) := box36647_15_gram703_run16Rows.map Grid.ofRows
private theorem box36647_15_gram703_run16_eq : (box36647_15_gram703_run8.bind (run row36647Orientation.signs 8 0xa482823032a1327031606384635453427061327082a943a8216586a46194a96498549254915480546152605250427061a32131603120)) = box36647_15_gram703_run16 := by decide +kernel

private def box36647_15_gram703_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram703_run16.bind (run row36647Orientation.signs 8 0xa482823032a1327031606384635453427061327082a943a8216586a46194a964985492549154))).map Grid.toRows)
private def box36647_15_gram703_run24 : Option (Grid 11) := box36647_15_gram703_run24Rows.map Grid.ofRows
private theorem box36647_15_gram703_run24_eq : (box36647_15_gram703_run16.bind (run row36647Orientation.signs 8 0xa482823032a1327031606384635453427061327082a943a8216586a46194a964985492549154)) = box36647_15_gram703_run24 := by decide +kernel

private def box36647_15_gram703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram703_run24.bind (run row36647Orientation.signs 8 0xa482823032a1327031606384635453427061327082a9))).map Grid.toRows)
private def box36647_15_gram703_run32 : Option (Grid 11) := box36647_15_gram703_run32Rows.map Grid.ofRows
private theorem box36647_15_gram703_run32_eq : (box36647_15_gram703_run24.bind (run row36647Orientation.signs 8 0xa482823032a1327031606384635453427061327082a9)) = box36647_15_gram703_run32 := by decide +kernel

private def box36647_15_gram703_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram703_run32.bind (run row36647Orientation.signs 3 0xa482823032a1))).map Grid.toRows)
private def box36647_15_gram703_run40 : Option (Grid 11) := box36647_15_gram703_run40Rows.map Grid.ofRows
private theorem box36647_15_gram703_run40_eq : (box36647_15_gram703_run32.bind (run row36647Orientation.signs 3 0xa482823032a1)) = box36647_15_gram703_run40 := by decide +kernel

private theorem box36647_15_gram703_run : box36647_15_gram701_right.bind (run row36647Orientation.signs 43 0xa482823032a1327031606384635453427061327082a943a8216586a46194a96498549254915480546152605250427061a3213160312085a98096a4654265216561949564985491547154905460524052504242515041) = box36647_15_gram703_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0xa482823032a1327031606384635453427061327082a943a8216586a46194a96498549254915480546152605250427061a3213160312085a98096a4654265216561949564985491547154905460524052504242515041 box36647_15_gram703_run0_eq (run_from_eq row36647Orientation.signs 8 27 0xa482823032a1327031606384635453427061327082a943a8216586a46194a96498549254915480546152605250427061a3213160312085a98096a46542652165619495649854 box36647_15_gram703_run8_eq (run_from_eq row36647Orientation.signs 8 19 0xa482823032a1327031606384635453427061327082a943a8216586a46194a96498549254915480546152605250427061a32131603120 box36647_15_gram703_run16_eq (run_from_eq row36647Orientation.signs 8 11 0xa482823032a1327031606384635453427061327082a943a8216586a46194a964985492549154 box36647_15_gram703_run24_eq (run_from_eq row36647Orientation.signs 8 3 0xa482823032a1327031606384635453427061327082a9 box36647_15_gram703_run32_eq (box36647_15_gram703_run40_eq)))))

def box36647_15_gram703 : Tree 11 := .close 43 0xa482823032a1327031606384635453427061327082a943a8216586a46194a96498549254915480546152605250427061a3213160312085a98096a4654265216561949564985491547154905460524052504242515041
private theorem box36647_15_gram703_checked : box36647_15_gram703.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram701_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram703_run (by decide +kernel)

def box36647_15_gram701 : Tree 11 := .split 16 0x638450626152904185a686a4a96491544051a465a26542659564637276526052 4 5 (10776648116988) box36647_15_gram702 box36647_15_gram703
private theorem box36647_15_gram701_checked : box36647_15_gram701.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram697_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram701_run box36647_15_gram701_left_eq box36647_15_gram701_right_eq box36647_15_gram702_checked box36647_15_gram703_checked

def box36647_15_gram697 : Tree 11 := .split 6 0x215443a882a6a46542659864 5 6 (164259653656738) box36647_15_gram698 box36647_15_gram701
private theorem box36647_15_gram697_checked : box36647_15_gram697.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram687_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram697_run box36647_15_gram697_left_eq box36647_15_gram697_right_eq box36647_15_gram698_checked box36647_15_gram701_checked

def box36647_15_gram687 : Tree 11 := .split 1 0x5041 4 6 (-164259653656738) box36647_15_gram688 box36647_15_gram697
private theorem box36647_15_gram687_checked : box36647_15_gram687.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram686_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram687_run box36647_15_gram687_left_eq box36647_15_gram687_right_eq box36647_15_gram688_checked box36647_15_gram697_checked

private def box36647_15_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram686_right.bind (run row36647Orientation.signs 3 0x8154a0626052))).map Grid.toRows)
private def box36647_15_gram704_run0 : Option (Grid 11) := box36647_15_gram704_run0Rows.map Grid.ofRows
private theorem box36647_15_gram704_run0_eq : (box36647_15_gram686_right.bind (run row36647Orientation.signs 3 0x8154a0626052)) = box36647_15_gram704_run0 := by decide +kernel

private theorem box36647_15_gram704_run : box36647_15_gram686_right.bind (run row36647Orientation.signs 3 0x8154a0626052) = box36647_15_gram704_run0 :=
  box36647_15_gram704_run0_eq

private def box36647_15_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram704_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram704_left : Option (Grid 11) := box36647_15_gram704_leftRows.map Grid.ofRows
private theorem box36647_15_gram704_left_eq : splitChild? row36647Orientation.signs box36647_15_gram704_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram704_left := by decide +kernel

private def box36647_15_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram704_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram704_right : Option (Grid 11) := box36647_15_gram704_rightRows.map Grid.ofRows
private theorem box36647_15_gram704_right_eq : splitChild? row36647Orientation.signs box36647_15_gram704_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram704_right := by decide +kernel

private def box36647_15_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram704_left.bind (run row36647Orientation.signs 7 0x21a661949864915482a686949564))).map Grid.toRows)
private def box36647_15_gram705_run0 : Option (Grid 11) := box36647_15_gram705_run0Rows.map Grid.ofRows
private theorem box36647_15_gram705_run0_eq : (box36647_15_gram704_left.bind (run row36647Orientation.signs 7 0x21a661949864915482a686949564)) = box36647_15_gram705_run0 := by decide +kernel

private theorem box36647_15_gram705_run : box36647_15_gram704_left.bind (run row36647Orientation.signs 7 0x21a661949864915482a686949564) = box36647_15_gram705_run0 :=
  box36647_15_gram705_run0_eq

private def box36647_15_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram705_run0 0 0 5 6 (164259653656738) false).map Grid.toRows)
private def box36647_15_gram705_left : Option (Grid 11) := box36647_15_gram705_leftRows.map Grid.ofRows
private theorem box36647_15_gram705_left_eq : splitChild? row36647Orientation.signs box36647_15_gram705_run0 0 0 5 6 (164259653656738) false = box36647_15_gram705_left := by decide +kernel

private def box36647_15_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram705_run0 0 0 5 6 (164259653656738) true).map Grid.toRows)
private def box36647_15_gram705_right : Option (Grid 11) := box36647_15_gram705_rightRows.map Grid.ofRows
private theorem box36647_15_gram705_right_eq : splitChild? row36647Orientation.signs box36647_15_gram705_run0 0 0 5 6 (164259653656738) true = box36647_15_gram705_right := by decide +kernel

private def box36647_15_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram705_left.bind (run row36647Orientation.signs 8 0x60525061615240515021215421656194a96491544251a465a2654265216595646154))).map Grid.toRows)
private def box36647_15_gram706_run0 : Option (Grid 11) := box36647_15_gram706_run0Rows.map Grid.ofRows
private theorem box36647_15_gram706_run0_eq : (box36647_15_gram705_left.bind (run row36647Orientation.signs 8 0x60525061615240515021215421656194a96491544251a465a2654265216595646154)) = box36647_15_gram706_run0 := by decide +kernel

private def box36647_15_gram706_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram706_run0.bind (run row36647Orientation.signs 8 0x60525061615240515021215421656194a964))).map Grid.toRows)
private def box36647_15_gram706_run8 : Option (Grid 11) := box36647_15_gram706_run8Rows.map Grid.ofRows
private theorem box36647_15_gram706_run8_eq : (box36647_15_gram706_run0.bind (run row36647Orientation.signs 8 0x60525061615240515021215421656194a964)) = box36647_15_gram706_run8 := by decide +kernel

private def box36647_15_gram706_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram706_run8.bind (run row36647Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36647_15_gram706_run16 : Option (Grid 11) := box36647_15_gram706_run16Rows.map Grid.ofRows
private theorem box36647_15_gram706_run16_eq : (box36647_15_gram706_run8.bind (run row36647Orientation.signs 1 0x6052)) = box36647_15_gram706_run16 := by decide +kernel

private theorem box36647_15_gram706_run : box36647_15_gram705_left.bind (run row36647Orientation.signs 17 0x60525061615240515021215421656194a96491544251a465a2654265216595646154) = box36647_15_gram706_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x60525061615240515021215421656194a96491544251a465a2654265216595646154 box36647_15_gram706_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x60525061615240515021215421656194a964 box36647_15_gram706_run8_eq (box36647_15_gram706_run16_eq))

private def box36647_15_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram706_run16 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram706_left : Option (Grid 11) := box36647_15_gram706_leftRows.map Grid.ofRows
private theorem box36647_15_gram706_left_eq : splitChild? row36647Orientation.signs box36647_15_gram706_run16 0 0 4 5 (23055288560168) false = box36647_15_gram706_left := by decide +kernel

private def box36647_15_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram706_run16 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram706_right : Option (Grid 11) := box36647_15_gram706_rightRows.map Grid.ofRows
private theorem box36647_15_gram706_right_eq : splitChild? row36647Orientation.signs box36647_15_gram706_run16 0 0 4 5 (23055288560168) true = box36647_15_gram706_right := by decide +kernel

private def box36647_15_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram706_left.bind (run row36647Orientation.signs 8 0x419090a840a8809686a59854905460528542a961a06150618610821085a982a981a990a840a8a1659854805461526052a961a061405190418041502185a681a6a16586a491542154615260525061a4654265956481546154215442514051))).map Grid.toRows)
private def box36647_15_gram707_run0 : Option (Grid 11) := box36647_15_gram707_run0Rows.map Grid.ofRows
private theorem box36647_15_gram707_run0_eq : (box36647_15_gram706_left.bind (run row36647Orientation.signs 8 0x419090a840a8809686a59854905460528542a961a06150618610821085a982a981a990a840a8a1659854805461526052a961a061405190418041502185a681a6a16586a491542154615260525061a4654265956481546154215442514051)) = box36647_15_gram707_run0 := by decide +kernel

private def box36647_15_gram707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram707_run0.bind (run row36647Orientation.signs 8 0x419090a840a8809686a59854905460528542a961a06150618610821085a982a981a990a840a8a1659854805461526052a961a061405190418041502185a681a6a16586a491542154615260525061))).map Grid.toRows)
private def box36647_15_gram707_run8 : Option (Grid 11) := box36647_15_gram707_run8Rows.map Grid.ofRows
private theorem box36647_15_gram707_run8_eq : (box36647_15_gram707_run0.bind (run row36647Orientation.signs 8 0x419090a840a8809686a59854905460528542a961a06150618610821085a982a981a990a840a8a1659854805461526052a961a061405190418041502185a681a6a16586a491542154615260525061)) = box36647_15_gram707_run8 := by decide +kernel

private def box36647_15_gram707_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram707_run8.bind (run row36647Orientation.signs 8 0x419090a840a8809686a59854905460528542a961a06150618610821085a982a981a990a840a8a1659854805461526052a961a061405190418041502185a6))).map Grid.toRows)
private def box36647_15_gram707_run16 : Option (Grid 11) := box36647_15_gram707_run16Rows.map Grid.ofRows
private theorem box36647_15_gram707_run16_eq : (box36647_15_gram707_run8.bind (run row36647Orientation.signs 8 0x419090a840a8809686a59854905460528542a961a06150618610821085a982a981a990a840a8a1659854805461526052a961a061405190418041502185a6)) = box36647_15_gram707_run16 := by decide +kernel

private def box36647_15_gram707_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram707_run16.bind (run row36647Orientation.signs 8 0x419090a840a8809686a59854905460528542a961a06150618610821085a982a981a990a840a8a165985480546152))).map Grid.toRows)
private def box36647_15_gram707_run24 : Option (Grid 11) := box36647_15_gram707_run24Rows.map Grid.ofRows
private theorem box36647_15_gram707_run24_eq : (box36647_15_gram707_run16.bind (run row36647Orientation.signs 8 0x419090a840a8809686a59854905460528542a961a06150618610821085a982a981a990a840a8a165985480546152)) = box36647_15_gram707_run24 := by decide +kernel

private def box36647_15_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram707_run24.bind (run row36647Orientation.signs 8 0x419090a840a8809686a59854905460528542a961a06150618610821085a9))).map Grid.toRows)
private def box36647_15_gram707_run32 : Option (Grid 11) := box36647_15_gram707_run32Rows.map Grid.ofRows
private theorem box36647_15_gram707_run32_eq : (box36647_15_gram707_run24.bind (run row36647Orientation.signs 8 0x419090a840a8809686a59854905460528542a961a06150618610821085a9)) = box36647_15_gram707_run32 := by decide +kernel

private def box36647_15_gram707_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram707_run32.bind (run row36647Orientation.signs 7 0x419090a840a8809686a598549054))).map Grid.toRows)
private def box36647_15_gram707_run40 : Option (Grid 11) := box36647_15_gram707_run40Rows.map Grid.ofRows
private theorem box36647_15_gram707_run40_eq : (box36647_15_gram707_run32.bind (run row36647Orientation.signs 7 0x419090a840a8809686a598549054)) = box36647_15_gram707_run40 := by decide +kernel

private theorem box36647_15_gram707_run : box36647_15_gram706_left.bind (run row36647Orientation.signs 47 0x419090a840a8809686a59854905460528542a961a06150618610821085a982a981a990a840a8a1659854805461526052a961a061405190418041502185a681a6a16586a491542154615260525061a4654265956481546154215442514051) = box36647_15_gram707_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x419090a840a8809686a59854905460528542a961a06150618610821085a982a981a990a840a8a1659854805461526052a961a061405190418041502185a681a6a16586a491542154615260525061a4654265956481546154215442514051 box36647_15_gram707_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x419090a840a8809686a59854905460528542a961a06150618610821085a982a981a990a840a8a1659854805461526052a961a061405190418041502185a681a6a16586a491542154615260525061 box36647_15_gram707_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x419090a840a8809686a59854905460528542a961a06150618610821085a982a981a990a840a8a1659854805461526052a961a061405190418041502185a6 box36647_15_gram707_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x419090a840a8809686a59854905460528542a961a06150618610821085a982a981a990a840a8a165985480546152 box36647_15_gram707_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x419090a840a8809686a59854905460528542a961a06150618610821085a9 box36647_15_gram707_run32_eq (box36647_15_gram707_run40_eq)))))

def box36647_15_gram707 : Tree 11 := .close 47 0x419090a840a8809686a59854905460528542a961a06150618610821085a982a981a990a840a8a1659854805461526052a961a061405190418041502185a681a6a16586a491542154615260525061a4654265956481546154215442514051
private theorem box36647_15_gram707_checked : box36647_15_gram707.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram706_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram707_run (by decide +kernel)

private def box36647_15_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram706_right.bind (run row36647Orientation.signs 8 0xa098a08498549054a961a06185a990a840a8a165985491548054a45261526052a961a0615061405190418041502185a985a681a64265a16586a4a9649564915461542154a4524251))).map Grid.toRows)
private def box36647_15_gram708_run0 : Option (Grid 11) := box36647_15_gram708_run0Rows.map Grid.ofRows
private theorem box36647_15_gram708_run0_eq : (box36647_15_gram706_right.bind (run row36647Orientation.signs 8 0xa098a08498549054a961a06185a990a840a8a165985491548054a45261526052a961a0615061405190418041502185a985a681a64265a16586a4a9649564915461542154a4524251)) = box36647_15_gram708_run0 := by decide +kernel

private def box36647_15_gram708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram708_run0.bind (run row36647Orientation.signs 8 0xa098a08498549054a961a06185a990a840a8a165985491548054a45261526052a961a0615061405190418041502185a985a681a64265a165))).map Grid.toRows)
private def box36647_15_gram708_run8 : Option (Grid 11) := box36647_15_gram708_run8Rows.map Grid.ofRows
private theorem box36647_15_gram708_run8_eq : (box36647_15_gram708_run0.bind (run row36647Orientation.signs 8 0xa098a08498549054a961a06185a990a840a8a165985491548054a45261526052a961a0615061405190418041502185a985a681a64265a165)) = box36647_15_gram708_run8 := by decide +kernel

private def box36647_15_gram708_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram708_run8.bind (run row36647Orientation.signs 8 0xa098a08498549054a961a06185a990a840a8a165985491548054a45261526052a961a06150614051))).map Grid.toRows)
private def box36647_15_gram708_run16 : Option (Grid 11) := box36647_15_gram708_run16Rows.map Grid.ofRows
private theorem box36647_15_gram708_run16_eq : (box36647_15_gram708_run8.bind (run row36647Orientation.signs 8 0xa098a08498549054a961a06185a990a840a8a165985491548054a45261526052a961a06150614051)) = box36647_15_gram708_run16 := by decide +kernel

private def box36647_15_gram708_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram708_run16.bind (run row36647Orientation.signs 8 0xa098a08498549054a961a06185a990a840a8a16598549154))).map Grid.toRows)
private def box36647_15_gram708_run24 : Option (Grid 11) := box36647_15_gram708_run24Rows.map Grid.ofRows
private theorem box36647_15_gram708_run24_eq : (box36647_15_gram708_run16.bind (run row36647Orientation.signs 8 0xa098a08498549054a961a06185a990a840a8a16598549154)) = box36647_15_gram708_run24 := by decide +kernel

private def box36647_15_gram708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram708_run24.bind (run row36647Orientation.signs 4 0xa098a08498549054))).map Grid.toRows)
private def box36647_15_gram708_run32 : Option (Grid 11) := box36647_15_gram708_run32Rows.map Grid.ofRows
private theorem box36647_15_gram708_run32_eq : (box36647_15_gram708_run24.bind (run row36647Orientation.signs 4 0xa098a08498549054)) = box36647_15_gram708_run32 := by decide +kernel

private theorem box36647_15_gram708_run : box36647_15_gram706_right.bind (run row36647Orientation.signs 36 0xa098a08498549054a961a06185a990a840a8a165985491548054a45261526052a961a0615061405190418041502185a985a681a64265a16586a4a9649564915461542154a4524251) = box36647_15_gram708_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa098a08498549054a961a06185a990a840a8a165985491548054a45261526052a961a0615061405190418041502185a985a681a64265a16586a4a9649564915461542154a4524251 box36647_15_gram708_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa098a08498549054a961a06185a990a840a8a165985491548054a45261526052a961a0615061405190418041502185a985a681a64265a165 box36647_15_gram708_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa098a08498549054a961a06185a990a840a8a165985491548054a45261526052a961a06150614051 box36647_15_gram708_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa098a08498549054a961a06185a990a840a8a16598549154 box36647_15_gram708_run24_eq (box36647_15_gram708_run32_eq))))

def box36647_15_gram708 : Tree 11 := .close 36 0xa098a08498549054a961a06185a990a840a8a165985491548054a45261526052a961a0615061405190418041502185a985a681a64265a16586a4a9649564915461542154a4524251
private theorem box36647_15_gram708_checked : box36647_15_gram708.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram706_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram708_run (by decide +kernel)

def box36647_15_gram706 : Tree 11 := .split 17 0x60525061615240515021215421656194a96491544251a465a2654265216595646154 4 5 (23055288560168) box36647_15_gram707 box36647_15_gram708
private theorem box36647_15_gram706_checked : box36647_15_gram706.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram705_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram706_run box36647_15_gram706_left_eq box36647_15_gram706_right_eq box36647_15_gram707_checked box36647_15_gram708_checked

private def box36647_15_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram705_right.bind (run row36647Orientation.signs 8 0x615221656194915485a621a6a26542659564))).map Grid.toRows)
private def box36647_15_gram709_run0 : Option (Grid 11) := box36647_15_gram709_run0Rows.map Grid.ofRows
private theorem box36647_15_gram709_run0_eq : (box36647_15_gram705_right.bind (run row36647Orientation.signs 8 0x615221656194915485a621a6a26542659564)) = box36647_15_gram709_run0 := by decide +kernel

private def box36647_15_gram709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram709_run0.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_15_gram709_run8 : Option (Grid 11) := box36647_15_gram709_run8Rows.map Grid.ofRows
private theorem box36647_15_gram709_run8_eq : (box36647_15_gram709_run0.bind (run row36647Orientation.signs 1 0x6152)) = box36647_15_gram709_run8 := by decide +kernel

private theorem box36647_15_gram709_run : box36647_15_gram705_right.bind (run row36647Orientation.signs 9 0x615221656194915485a621a6a26542659564) = box36647_15_gram709_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x615221656194915485a621a6a26542659564 box36647_15_gram709_run0_eq (box36647_15_gram709_run8_eq)

private def box36647_15_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram709_run8 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram709_left : Option (Grid 11) := box36647_15_gram709_leftRows.map Grid.ofRows
private theorem box36647_15_gram709_left_eq : splitChild? row36647Orientation.signs box36647_15_gram709_run8 0 0 4 5 (23055288560168) false = box36647_15_gram709_left := by decide +kernel

private def box36647_15_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram709_run8 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram709_right : Option (Grid 11) := box36647_15_gram709_rightRows.map Grid.ofRows
private theorem box36647_15_gram709_right_eq : splitChild? row36647Orientation.signs box36647_15_gram709_run8 0 0 4 5 (23055288560168) true = box36647_15_gram709_right := by decide +kernel

private def box36647_15_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram709_left.bind (run row36647Orientation.signs 8 0x84a2a4828210815480548542821085a982a981a998548054a96185a98095a165985490546152a96140519041502185a9a964985492549154615421546152a4654265216561949564915481544251))).map Grid.toRows)
private def box36647_15_gram710_run0 : Option (Grid 11) := box36647_15_gram710_run0Rows.map Grid.ofRows
private theorem box36647_15_gram710_run0_eq : (box36647_15_gram709_left.bind (run row36647Orientation.signs 8 0x84a2a4828210815480548542821085a982a981a998548054a96185a98095a165985490546152a96140519041502185a9a964985492549154615421546152a4654265216561949564915481544251)) = box36647_15_gram710_run0 := by decide +kernel

private def box36647_15_gram710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram710_run0.bind (run row36647Orientation.signs 8 0x84a2a4828210815480548542821085a982a981a998548054a96185a98095a165985490546152a96140519041502185a9a964985492549154615421546152))).map Grid.toRows)
private def box36647_15_gram710_run8 : Option (Grid 11) := box36647_15_gram710_run8Rows.map Grid.ofRows
private theorem box36647_15_gram710_run8_eq : (box36647_15_gram710_run0.bind (run row36647Orientation.signs 8 0x84a2a4828210815480548542821085a982a981a998548054a96185a98095a165985490546152a96140519041502185a9a964985492549154615421546152)) = box36647_15_gram710_run8 := by decide +kernel

private def box36647_15_gram710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram710_run8.bind (run row36647Orientation.signs 8 0x84a2a4828210815480548542821085a982a981a998548054a96185a98095a165985490546152a961405190415021))).map Grid.toRows)
private def box36647_15_gram710_run16 : Option (Grid 11) := box36647_15_gram710_run16Rows.map Grid.ofRows
private theorem box36647_15_gram710_run16_eq : (box36647_15_gram710_run8.bind (run row36647Orientation.signs 8 0x84a2a4828210815480548542821085a982a981a998548054a96185a98095a165985490546152a961405190415021)) = box36647_15_gram710_run16 := by decide +kernel

private def box36647_15_gram710_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram710_run16.bind (run row36647Orientation.signs 8 0x84a2a4828210815480548542821085a982a981a998548054a96185a98095))).map Grid.toRows)
private def box36647_15_gram710_run24 : Option (Grid 11) := box36647_15_gram710_run24Rows.map Grid.ofRows
private theorem box36647_15_gram710_run24_eq : (box36647_15_gram710_run16.bind (run row36647Orientation.signs 8 0x84a2a4828210815480548542821085a982a981a998548054a96185a98095)) = box36647_15_gram710_run24 := by decide +kernel

private def box36647_15_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram710_run24.bind (run row36647Orientation.signs 7 0x84a2a48282108154805485428210))).map Grid.toRows)
private def box36647_15_gram710_run32 : Option (Grid 11) := box36647_15_gram710_run32Rows.map Grid.ofRows
private theorem box36647_15_gram710_run32_eq : (box36647_15_gram710_run24.bind (run row36647Orientation.signs 7 0x84a2a48282108154805485428210)) = box36647_15_gram710_run32 := by decide +kernel

private theorem box36647_15_gram710_run : box36647_15_gram709_left.bind (run row36647Orientation.signs 39 0x84a2a4828210815480548542821085a982a981a998548054a96185a98095a165985490546152a96140519041502185a9a964985492549154615421546152a4654265216561949564915481544251) = box36647_15_gram710_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x84a2a4828210815480548542821085a982a981a998548054a96185a98095a165985490546152a96140519041502185a9a964985492549154615421546152a4654265216561949564915481544251 box36647_15_gram710_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x84a2a4828210815480548542821085a982a981a998548054a96185a98095a165985490546152a96140519041502185a9a964985492549154615421546152 box36647_15_gram710_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x84a2a4828210815480548542821085a982a981a998548054a96185a98095a165985490546152a961405190415021 box36647_15_gram710_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x84a2a4828210815480548542821085a982a981a998548054a96185a98095 box36647_15_gram710_run24_eq (box36647_15_gram710_run32_eq))))

def box36647_15_gram710 : Tree 11 := .close 39 0x84a2a4828210815480548542821085a982a981a998548054a96185a98095a165985490546152a96140519041502185a9a964985492549154615421546152a4654265216561949564915481544251
private theorem box36647_15_gram710_checked : box36647_15_gram710.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram709_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram710_run (by decide +kernel)

private def box36647_15_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram709_right.bind (run row36647Orientation.signs 8 0x8054504240818120821085a982a981a940a898548054a961a0614051a021502185a98095a16598549154615421546152a9619051502185a9a4654265a9649564915481542154a45242515041))).map Grid.toRows)
private def box36647_15_gram711_run0 : Option (Grid 11) := box36647_15_gram711_run0Rows.map Grid.ofRows
private theorem box36647_15_gram711_run0_eq : (box36647_15_gram709_right.bind (run row36647Orientation.signs 8 0x8054504240818120821085a982a981a940a898548054a961a0614051a021502185a98095a16598549154615421546152a9619051502185a9a4654265a9649564915481542154a45242515041)) = box36647_15_gram711_run0 := by decide +kernel

private def box36647_15_gram711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram711_run0.bind (run row36647Orientation.signs 8 0x8054504240818120821085a982a981a940a898548054a961a0614051a021502185a98095a16598549154615421546152a9619051502185a9a4654265))).map Grid.toRows)
private def box36647_15_gram711_run8 : Option (Grid 11) := box36647_15_gram711_run8Rows.map Grid.ofRows
private theorem box36647_15_gram711_run8_eq : (box36647_15_gram711_run0.bind (run row36647Orientation.signs 8 0x8054504240818120821085a982a981a940a898548054a961a0614051a021502185a98095a16598549154615421546152a9619051502185a9a4654265)) = box36647_15_gram711_run8 := by decide +kernel

private def box36647_15_gram711_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram711_run8.bind (run row36647Orientation.signs 8 0x8054504240818120821085a982a981a940a898548054a961a0614051a021502185a98095a165985491546154))).map Grid.toRows)
private def box36647_15_gram711_run16 : Option (Grid 11) := box36647_15_gram711_run16Rows.map Grid.ofRows
private theorem box36647_15_gram711_run16_eq : (box36647_15_gram711_run8.bind (run row36647Orientation.signs 8 0x8054504240818120821085a982a981a940a898548054a961a0614051a021502185a98095a165985491546154)) = box36647_15_gram711_run16 := by decide +kernel

private def box36647_15_gram711_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram711_run16.bind (run row36647Orientation.signs 8 0x8054504240818120821085a982a981a940a898548054a961a0614051))).map Grid.toRows)
private def box36647_15_gram711_run24 : Option (Grid 11) := box36647_15_gram711_run24Rows.map Grid.ofRows
private theorem box36647_15_gram711_run24_eq : (box36647_15_gram711_run16.bind (run row36647Orientation.signs 8 0x8054504240818120821085a982a981a940a898548054a961a0614051)) = box36647_15_gram711_run24 := by decide +kernel

private def box36647_15_gram711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram711_run24.bind (run row36647Orientation.signs 6 0x8054504240818120821085a9))).map Grid.toRows)
private def box36647_15_gram711_run32 : Option (Grid 11) := box36647_15_gram711_run32Rows.map Grid.ofRows
private theorem box36647_15_gram711_run32_eq : (box36647_15_gram711_run24.bind (run row36647Orientation.signs 6 0x8054504240818120821085a9)) = box36647_15_gram711_run32 := by decide +kernel

private theorem box36647_15_gram711_run : box36647_15_gram709_right.bind (run row36647Orientation.signs 38 0x8054504240818120821085a982a981a940a898548054a961a0614051a021502185a98095a16598549154615421546152a9619051502185a9a4654265a9649564915481542154a45242515041) = box36647_15_gram711_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x8054504240818120821085a982a981a940a898548054a961a0614051a021502185a98095a16598549154615421546152a9619051502185a9a4654265a9649564915481542154a45242515041 box36647_15_gram711_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x8054504240818120821085a982a981a940a898548054a961a0614051a021502185a98095a16598549154615421546152a9619051502185a9a4654265 box36647_15_gram711_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x8054504240818120821085a982a981a940a898548054a961a0614051a021502185a98095a165985491546154 box36647_15_gram711_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x8054504240818120821085a982a981a940a898548054a961a0614051 box36647_15_gram711_run24_eq (box36647_15_gram711_run32_eq))))

def box36647_15_gram711 : Tree 11 := .close 38 0x8054504240818120821085a982a981a940a898548054a961a0614051a021502185a98095a16598549154615421546152a9619051502185a9a4654265a9649564915481542154a45242515041
private theorem box36647_15_gram711_checked : box36647_15_gram711.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram709_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram711_run (by decide +kernel)

def box36647_15_gram709 : Tree 11 := .split 9 0x615221656194915485a621a6a26542659564 4 5 (23055288560168) box36647_15_gram710 box36647_15_gram711
private theorem box36647_15_gram709_checked : box36647_15_gram709.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram705_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram709_run box36647_15_gram709_left_eq box36647_15_gram709_right_eq box36647_15_gram710_checked box36647_15_gram711_checked

def box36647_15_gram705 : Tree 11 := .split 7 0x21a661949864915482a686949564 5 6 (164259653656738) box36647_15_gram706 box36647_15_gram709
private theorem box36647_15_gram705_checked : box36647_15_gram705.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram704_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram705_run box36647_15_gram705_left_eq box36647_15_gram705_right_eq box36647_15_gram706_checked box36647_15_gram709_checked

private def box36647_15_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram704_right.bind (run row36647Orientation.signs 6 0x82a621a66194915495646154))).map Grid.toRows)
private def box36647_15_gram712_run0 : Option (Grid 11) := box36647_15_gram712_run0Rows.map Grid.ofRows
private theorem box36647_15_gram712_run0_eq : (box36647_15_gram704_right.bind (run row36647Orientation.signs 6 0x82a621a66194915495646154)) = box36647_15_gram712_run0 := by decide +kernel

private theorem box36647_15_gram712_run : box36647_15_gram704_right.bind (run row36647Orientation.signs 6 0x82a621a66194915495646154) = box36647_15_gram712_run0 :=
  box36647_15_gram712_run0_eq

private def box36647_15_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram712_run0 0 0 5 6 (164259653656738) false).map Grid.toRows)
private def box36647_15_gram712_left : Option (Grid 11) := box36647_15_gram712_leftRows.map Grid.ofRows
private theorem box36647_15_gram712_left_eq : splitChild? row36647Orientation.signs box36647_15_gram712_run0 0 0 5 6 (164259653656738) false = box36647_15_gram712_left := by decide +kernel

private def box36647_15_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram712_run0 0 0 5 6 (164259653656738) true).map Grid.toRows)
private def box36647_15_gram712_right : Option (Grid 11) := box36647_15_gram712_rightRows.map Grid.ofRows
private theorem box36647_15_gram712_right_eq : splitChild? row36647Orientation.signs box36647_15_gram712_run0 0 0 5 6 (164259653656738) true = box36647_15_gram712_right := by decide +kernel

private def box36647_15_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram712_left.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a061906185a981a985a68096986491649254915461526052a9615061904150214021a16586a4a964956491646154215464526152425140515021a465a265426521656154))).map Grid.toRows)
private def box36647_15_gram713_run0 : Option (Grid 11) := box36647_15_gram713_run0Rows.map Grid.ofRows
private theorem box36647_15_gram713_run0_eq : (box36647_15_gram712_left.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a061906185a981a985a68096986491649254915461526052a9615061904150214021a16586a4a964956491646154215464526152425140515021a465a265426521656154)) = box36647_15_gram713_run0 := by decide +kernel

private def box36647_15_gram713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram713_run0.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a061906185a981a985a68096986491649254915461526052a9615061904150214021a16586a4a964956491646154215464526152))).map Grid.toRows)
private def box36647_15_gram713_run8 : Option (Grid 11) := box36647_15_gram713_run8Rows.map Grid.ofRows
private theorem box36647_15_gram713_run8_eq : (box36647_15_gram713_run0.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a061906185a981a985a68096986491649254915461526052a9615061904150214021a16586a4a964956491646154215464526152)) = box36647_15_gram713_run8 := by decide +kernel

private def box36647_15_gram713_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram713_run8.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a061906185a981a985a68096986491649254915461526052a9615061904150214021a165))).map Grid.toRows)
private def box36647_15_gram713_run16 : Option (Grid 11) := box36647_15_gram713_run16Rows.map Grid.ofRows
private theorem box36647_15_gram713_run16_eq : (box36647_15_gram713_run8.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a061906185a981a985a68096986491649254915461526052a9615061904150214021a165)) = box36647_15_gram713_run16 := by decide +kernel

private def box36647_15_gram713_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram713_run16.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a061906185a981a985a680969864916492549154))).map Grid.toRows)
private def box36647_15_gram713_run24 : Option (Grid 11) := box36647_15_gram713_run24Rows.map Grid.ofRows
private theorem box36647_15_gram713_run24_eq : (box36647_15_gram713_run16.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a061906185a981a985a680969864916492549154)) = box36647_15_gram713_run24 := by decide +kernel

private def box36647_15_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram713_run24.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a0619061))).map Grid.toRows)
private def box36647_15_gram713_run32 : Option (Grid 11) := box36647_15_gram713_run32Rows.map Grid.ofRows
private theorem box36647_15_gram713_run32_eq : (box36647_15_gram713_run24.bind (run row36647Orientation.signs 8 0xa4828290821082a990a898548054a961a0619061)) = box36647_15_gram713_run32 := by decide +kernel

private def box36647_15_gram713_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram713_run32.bind (run row36647Orientation.signs 2 0xa4828290))).map Grid.toRows)
private def box36647_15_gram713_run40 : Option (Grid 11) := box36647_15_gram713_run40Rows.map Grid.ofRows
private theorem box36647_15_gram713_run40_eq : (box36647_15_gram713_run32.bind (run row36647Orientation.signs 2 0xa4828290)) = box36647_15_gram713_run40 := by decide +kernel

private theorem box36647_15_gram713_run : box36647_15_gram712_left.bind (run row36647Orientation.signs 42 0xa4828290821082a990a898548054a961a061906185a981a985a68096986491649254915461526052a9615061904150214021a16586a4a964956491646154215464526152425140515021a465a265426521656154) = box36647_15_gram713_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0xa4828290821082a990a898548054a961a061906185a981a985a68096986491649254915461526052a9615061904150214021a16586a4a964956491646154215464526152425140515021a465a265426521656154 box36647_15_gram713_run0_eq (run_from_eq row36647Orientation.signs 8 26 0xa4828290821082a990a898548054a961a061906185a981a985a68096986491649254915461526052a9615061904150214021a16586a4a964956491646154215464526152 box36647_15_gram713_run8_eq (run_from_eq row36647Orientation.signs 8 18 0xa4828290821082a990a898548054a961a061906185a981a985a68096986491649254915461526052a9615061904150214021a165 box36647_15_gram713_run16_eq (run_from_eq row36647Orientation.signs 8 10 0xa4828290821082a990a898548054a961a061906185a981a985a680969864916492549154 box36647_15_gram713_run24_eq (run_from_eq row36647Orientation.signs 8 2 0xa4828290821082a990a898548054a961a0619061 box36647_15_gram713_run32_eq (box36647_15_gram713_run40_eq)))))

def box36647_15_gram713 : Tree 11 := .close 42 0xa4828290821082a990a898548054a961a061906185a981a985a68096986491649254915461526052a9615061904150214021a16586a4a964956491646154215464526152425140515021a465a265426521656154
private theorem box36647_15_gram713_checked : box36647_15_gram713.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram712_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram713_run (by decide +kernel)

private def box36647_15_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram712_right.bind (run row36647Orientation.signs 8 0x82108054806585a981a998546052a961506185a961528542a9614051502182a9986421546152216586a46194a96491544251a465a265426521659564))).map Grid.toRows)
private def box36647_15_gram714_run0 : Option (Grid 11) := box36647_15_gram714_run0Rows.map Grid.ofRows
private theorem box36647_15_gram714_run0_eq : (box36647_15_gram712_right.bind (run row36647Orientation.signs 8 0x82108054806585a981a998546052a961506185a961528542a9614051502182a9986421546152216586a46194a96491544251a465a265426521659564)) = box36647_15_gram714_run0 := by decide +kernel

private def box36647_15_gram714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram714_run0.bind (run row36647Orientation.signs 8 0x82108054806585a981a998546052a961506185a961528542a9614051502182a9986421546152216586a46194))).map Grid.toRows)
private def box36647_15_gram714_run8 : Option (Grid 11) := box36647_15_gram714_run8Rows.map Grid.ofRows
private theorem box36647_15_gram714_run8_eq : (box36647_15_gram714_run0.bind (run row36647Orientation.signs 8 0x82108054806585a981a998546052a961506185a961528542a9614051502182a9986421546152216586a46194)) = box36647_15_gram714_run8 := by decide +kernel

private def box36647_15_gram714_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram714_run8.bind (run row36647Orientation.signs 8 0x82108054806585a981a998546052a961506185a961528542a9614051))).map Grid.toRows)
private def box36647_15_gram714_run16 : Option (Grid 11) := box36647_15_gram714_run16Rows.map Grid.ofRows
private theorem box36647_15_gram714_run16_eq : (box36647_15_gram714_run8.bind (run row36647Orientation.signs 8 0x82108054806585a981a998546052a961506185a961528542a9614051)) = box36647_15_gram714_run16 := by decide +kernel

private def box36647_15_gram714_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram714_run16.bind (run row36647Orientation.signs 6 0x82108054806585a981a99854))).map Grid.toRows)
private def box36647_15_gram714_run24 : Option (Grid 11) := box36647_15_gram714_run24Rows.map Grid.ofRows
private theorem box36647_15_gram714_run24_eq : (box36647_15_gram714_run16.bind (run row36647Orientation.signs 6 0x82108054806585a981a99854)) = box36647_15_gram714_run24 := by decide +kernel

private theorem box36647_15_gram714_run : box36647_15_gram712_right.bind (run row36647Orientation.signs 30 0x82108054806585a981a998546052a961506185a961528542a9614051502182a9986421546152216586a46194a96491544251a465a265426521659564) = box36647_15_gram714_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x82108054806585a981a998546052a961506185a961528542a9614051502182a9986421546152216586a46194a96491544251a465a265426521659564 box36647_15_gram714_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x82108054806585a981a998546052a961506185a961528542a9614051502182a9986421546152216586a46194 box36647_15_gram714_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x82108054806585a981a998546052a961506185a961528542a9614051 box36647_15_gram714_run16_eq (box36647_15_gram714_run24_eq)))

private def box36647_15_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram714_run24 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram714_left : Option (Grid 11) := box36647_15_gram714_leftRows.map Grid.ofRows
private theorem box36647_15_gram714_left_eq : splitChild? row36647Orientation.signs box36647_15_gram714_run24 0 0 4 5 (23055288560168) false = box36647_15_gram714_left := by decide +kernel

private def box36647_15_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram714_run24 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram714_right : Option (Grid 11) := box36647_15_gram714_rightRows.map Grid.ofRows
private theorem box36647_15_gram714_right_eq : splitChild? row36647Orientation.signs box36647_15_gram714_run24 0 0 4 5 (23055288560168) true = box36647_15_gram714_right := by decide +kernel

private def box36647_15_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram714_left.bind (run row36647Orientation.signs 8 0x52a6a28686a482a4a482a4528610821082a981a94265a1659854815461548054854242514051))).map Grid.toRows)
private def box36647_15_gram715_run0 : Option (Grid 11) := box36647_15_gram715_run0Rows.map Grid.ofRows
private theorem box36647_15_gram715_run0_eq : (box36647_15_gram714_left.bind (run row36647Orientation.signs 8 0x52a6a28686a482a4a482a4528610821082a981a94265a1659854815461548054854242514051)) = box36647_15_gram715_run0 := by decide +kernel

private def box36647_15_gram715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram715_run0.bind (run row36647Orientation.signs 8 0x52a6a28686a482a4a482a4528610821082a981a94265))).map Grid.toRows)
private def box36647_15_gram715_run8 : Option (Grid 11) := box36647_15_gram715_run8Rows.map Grid.ofRows
private theorem box36647_15_gram715_run8_eq : (box36647_15_gram715_run0.bind (run row36647Orientation.signs 8 0x52a6a28686a482a4a482a4528610821082a981a94265)) = box36647_15_gram715_run8 := by decide +kernel

private def box36647_15_gram715_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram715_run8.bind (run row36647Orientation.signs 3 0x52a6a28686a4))).map Grid.toRows)
private def box36647_15_gram715_run16 : Option (Grid 11) := box36647_15_gram715_run16Rows.map Grid.ofRows
private theorem box36647_15_gram715_run16_eq : (box36647_15_gram715_run8.bind (run row36647Orientation.signs 3 0x52a6a28686a4)) = box36647_15_gram715_run16 := by decide +kernel

private theorem box36647_15_gram715_run : box36647_15_gram714_left.bind (run row36647Orientation.signs 19 0x52a6a28686a482a4a482a4528610821082a981a94265a1659854815461548054854242514051) = box36647_15_gram715_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x52a6a28686a482a4a482a4528610821082a981a94265a1659854815461548054854242514051 box36647_15_gram715_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x52a6a28686a482a4a482a4528610821082a981a94265 box36647_15_gram715_run8_eq (box36647_15_gram715_run16_eq))

def box36647_15_gram715 : Tree 11 := .close 19 0x52a6a28686a482a4a482a4528610821082a981a94265a1659854815461548054854242514051
private theorem box36647_15_gram715_checked : box36647_15_gram715.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram714_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram715_run (by decide +kernel)

private def box36647_15_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram714_right.bind (run row36647Orientation.signs 8 0x4095908540859854905480545021402185a94265a96495642154a45264524251))).map Grid.toRows)
private def box36647_15_gram716_run0 : Option (Grid 11) := box36647_15_gram716_run0Rows.map Grid.ofRows
private theorem box36647_15_gram716_run0_eq : (box36647_15_gram714_right.bind (run row36647Orientation.signs 8 0x4095908540859854905480545021402185a94265a96495642154a45264524251)) = box36647_15_gram716_run0 := by decide +kernel

private def box36647_15_gram716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram716_run0.bind (run row36647Orientation.signs 8 0x40959085408598549054805450214021))).map Grid.toRows)
private def box36647_15_gram716_run8 : Option (Grid 11) := box36647_15_gram716_run8Rows.map Grid.ofRows
private theorem box36647_15_gram716_run8_eq : (box36647_15_gram716_run0.bind (run row36647Orientation.signs 8 0x40959085408598549054805450214021)) = box36647_15_gram716_run8 := by decide +kernel

private theorem box36647_15_gram716_run : box36647_15_gram714_right.bind (run row36647Orientation.signs 16 0x4095908540859854905480545021402185a94265a96495642154a45264524251) = box36647_15_gram716_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x4095908540859854905480545021402185a94265a96495642154a45264524251 box36647_15_gram716_run0_eq (box36647_15_gram716_run8_eq)

def box36647_15_gram716 : Tree 11 := .close 16 0x4095908540859854905480545021402185a94265a96495642154a45264524251
private theorem box36647_15_gram716_checked : box36647_15_gram716.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram714_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram716_run (by decide +kernel)

def box36647_15_gram714 : Tree 11 := .split 30 0x82108054806585a981a998546052a961506185a961528542a9614051502182a9986421546152216586a46194a96491544251a465a265426521659564 4 5 (23055288560168) box36647_15_gram715 box36647_15_gram716
private theorem box36647_15_gram714_checked : box36647_15_gram714.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram712_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram714_run box36647_15_gram714_left_eq box36647_15_gram714_right_eq box36647_15_gram715_checked box36647_15_gram716_checked

def box36647_15_gram712 : Tree 11 := .split 6 0x82a621a66194915495646154 5 6 (164259653656738) box36647_15_gram713 box36647_15_gram714
private theorem box36647_15_gram712_checked : box36647_15_gram712.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram704_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram712_run box36647_15_gram712_left_eq box36647_15_gram712_right_eq box36647_15_gram713_checked box36647_15_gram714_checked

def box36647_15_gram704 : Tree 11 := .split 3 0x8154a0626052 4 6 (-164259653656738) box36647_15_gram705 box36647_15_gram712
private theorem box36647_15_gram704_checked : box36647_15_gram704.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram686_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram704_run box36647_15_gram704_left_eq box36647_15_gram704_right_eq box36647_15_gram705_checked box36647_15_gram712_checked

def box36647_15_gram686 : Tree 11 := .split 2 0x42a6a265 4 5 (16915968338578) box36647_15_gram687 box36647_15_gram704
theorem box36647_15_gram686_checked : box36647_15_gram686.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram685_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram686_run box36647_15_gram686_left_eq box36647_15_gram686_right_eq box36647_15_gram687_checked box36647_15_gram704_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
