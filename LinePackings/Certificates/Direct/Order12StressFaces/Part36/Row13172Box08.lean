module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13172 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13172_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13172Pattern row13172Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box13172_8_start : Option (Grid 12) := box13172_8_startRows.map Grid.ofRows
private theorem box13172_8_start_eq : (some (angleStart row13172Pattern row13172Cuts (206743370393976, 207112806300908))) = box13172_8_start := by decide +kernel

private def box13172_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_start.bind (run row13172Orientation.signs 12 0xb08686b964b942a7a9b642a6a276b085b7a2a3726372a072))).map Grid.toRows)
private def box13172_8_gram0_run0 : Option (Grid 12) := box13172_8_gram0_run0Rows.map Grid.ofRows
private theorem box13172_8_gram0_run0_eq : (box13172_8_start.bind (run row13172Orientation.signs 12 0xb08686b964b942a7a9b642a6a276b085b7a2a3726372a072)) = box13172_8_gram0_run0 := by decide +kernel

private theorem box13172_8_gram0_run : box13172_8_start.bind (run row13172Orientation.signs 12 0xb08686b964b942a7a9b642a6a276b085b7a2a3726372a072) = box13172_8_gram0_run0 :=
  box13172_8_gram0_run0_eq

private def box13172_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram0_run0 0 0 3 4 (111122647266996) false).map Grid.toRows)
private def box13172_8_gram0_left : Option (Grid 12) := box13172_8_gram0_leftRows.map Grid.ofRows
private theorem box13172_8_gram0_left_eq : splitChild? row13172Orientation.signs box13172_8_gram0_run0 0 0 3 4 (111122647266996) false = box13172_8_gram0_left := by decide +kernel

private def box13172_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram0_run0 0 0 3 4 (111122647266996) true).map Grid.toRows)
private def box13172_8_gram0_right : Option (Grid 12) := box13172_8_gram0_rightRows.map Grid.ofRows
private theorem box13172_8_gram0_right_eq : splitChild? row13172Orientation.signs box13172_8_gram0_run0 0 0 3 4 (111122647266996) true = box13172_8_gram0_right := by decide +kernel

private def box13172_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram0_left.bind (run row13172Orientation.signs 7 0xa57454baa57454baa57454baa574))).map Grid.toRows)
private def box13172_8_gram1_run0 : Option (Grid 12) := box13172_8_gram1_run0Rows.map Grid.ofRows
private theorem box13172_8_gram1_run0_eq : (box13172_8_gram0_left.bind (run row13172Orientation.signs 7 0xa57454baa57454baa57454baa574)) = box13172_8_gram1_run0 := by decide +kernel

private theorem box13172_8_gram1_run : box13172_8_gram0_left.bind (run row13172Orientation.signs 7 0xa57454baa57454baa57454baa574) = box13172_8_gram1_run0 :=
  box13172_8_gram1_run0_eq

private def box13172_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram1_run0 0 0 3 10 (-119987440105612) false).map Grid.toRows)
private def box13172_8_gram1_left : Option (Grid 12) := box13172_8_gram1_leftRows.map Grid.ofRows
private theorem box13172_8_gram1_left_eq : splitChild? row13172Orientation.signs box13172_8_gram1_run0 0 0 3 10 (-119987440105612) false = box13172_8_gram1_left := by decide +kernel

private def box13172_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram1_run0 0 0 3 10 (-119987440105612) true).map Grid.toRows)
private def box13172_8_gram1_right : Option (Grid 12) := box13172_8_gram1_rightRows.map Grid.ofRows
private theorem box13172_8_gram1_right_eq : splitChild? row13172Orientation.signs box13172_8_gram1_run0 0 0 3 10 (-119987440105612) true = box13172_8_gram1_right := by decide +kernel

private def box13172_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7))).map Grid.toRows)
private def box13172_8_gram2_run0 : Option (Grid 12) := box13172_8_gram2_run0Rows.map Grid.ofRows
private theorem box13172_8_gram2_run0_eq : (box13172_8_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7)) = box13172_8_gram2_run0 := by decide +kernel

private theorem box13172_8_gram2_run : box13172_8_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7) = box13172_8_gram2_run0 :=
  box13172_8_gram2_run0_eq

private def box13172_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram2_run0 0 0 3 4 (66676840832544) false).map Grid.toRows)
private def box13172_8_gram2_left : Option (Grid 12) := box13172_8_gram2_leftRows.map Grid.ofRows
private theorem box13172_8_gram2_left_eq : splitChild? row13172Orientation.signs box13172_8_gram2_run0 0 0 3 4 (66676840832544) false = box13172_8_gram2_left := by decide +kernel

private def box13172_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram2_run0 0 0 3 4 (66676840832544) true).map Grid.toRows)
private def box13172_8_gram2_right : Option (Grid 12) := box13172_8_gram2_rightRows.map Grid.ofRows
private theorem box13172_8_gram2_right_eq : splitChild? row13172Orientation.signs box13172_8_gram2_run0 0 0 3 4 (66676840832544) true = box13172_8_gram2_right := by decide +kernel

private def box13172_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram2_left.bind (run row13172Orientation.signs 18 0xa3b453745483b38553745483537454835374548384738753537453a7a574548384734031))).map Grid.toRows)
private def box13172_8_gram3_run0 : Option (Grid 12) := box13172_8_gram3_run0Rows.map Grid.ofRows
private theorem box13172_8_gram3_run0_eq : (box13172_8_gram2_left.bind (run row13172Orientation.signs 18 0xa3b453745483b38553745483537454835374548384738753537453a7a574548384734031)) = box13172_8_gram3_run0 := by decide +kernel

private theorem box13172_8_gram3_run : box13172_8_gram2_left.bind (run row13172Orientation.signs 18 0xa3b453745483b38553745483537454835374548384738753537453a7a574548384734031) = box13172_8_gram3_run0 :=
  box13172_8_gram3_run0_eq

private def box13172_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram3_run0 0 0 3 10 (-161087311181854) false).map Grid.toRows)
private def box13172_8_gram3_left : Option (Grid 12) := box13172_8_gram3_leftRows.map Grid.ofRows
private theorem box13172_8_gram3_left_eq : splitChild? row13172Orientation.signs box13172_8_gram3_run0 0 0 3 10 (-161087311181854) false = box13172_8_gram3_left := by decide +kernel

private def box13172_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram3_run0 0 0 3 10 (-161087311181854) true).map Grid.toRows)
private def box13172_8_gram3_right : Option (Grid 12) := box13172_8_gram3_rightRows.map Grid.ofRows
private theorem box13172_8_gram3_right_eq : splitChild? row13172Orientation.signs box13172_8_gram3_run0 0 0 3 10 (-161087311181854) true = box13172_8_gram3_right := by decide +kernel

private def box13172_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram3_left.bind (run row13172Orientation.signs 32 0x8275829482548473875384539243427172418231432132404230213032a75387a29672b542b5a3b4537454b381a3b78387539243a27142713240213074baa9b893b8b3a832a75387b296a29642b5b385a3b45374a8b354b3b783a87387539243a271427140712170324074baa9b893b8b3a85387b29642b5b385a3b45374b25454b3b783a873875392437043321093b8b3a8b29642b5b385a3b45374a8b354b3a8739243427140712170321093b8b3a8538742a6b2969286a276b385a3b453748254a8b354b376a3a87387537043a27142714071217063b9b385a3b4537454b37043407193b863b8b3a8b385537470a35483a873a073a031))).map Grid.toRows)
private def box13172_8_gram4_run0 : Option (Grid 12) := box13172_8_gram4_run0Rows.map Grid.ofRows
private theorem box13172_8_gram4_run0_eq : (box13172_8_gram3_left.bind (run row13172Orientation.signs 32 0x8275829482548473875384539243427172418231432132404230213032a75387a29672b542b5a3b4537454b381a3b78387539243a27142713240213074baa9b893b8b3a832a75387b296a29642b5b385a3b45374a8b354b3b783a87387539243a271427140712170324074baa9b893b8b3a85387b29642b5b385a3b45374b25454b3b783a873875392437043321093b8b3a8b29642b5b385a3b45374a8b354b3a8739243427140712170321093b8b3a8538742a6b2969286a276b385a3b453748254a8b354b376a3a87387537043a27142714071217063b9b385a3b4537454b37043407193b863b8b3a8b385537470a35483a873a073a031)) = box13172_8_gram4_run0 := by decide +kernel

private def box13172_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram4_run0.bind (run row13172Orientation.signs 32 0x8275829482548473875384539243427172418231432132404230213032a75387a29672b542b5a3b4537454b381a3b78387539243a27142713240213074baa9b893b8b3a832a75387b296a29642b5b385a3b45374a8b354b3b783a87387539243a271427140712170324074baa9b893b8b3a85387b29642b5b385a3b45374b25454b3b783a873875392437043321093b8b3a8b29642b5b385a3b45374a8b354b3a8739243427140712170321093b8b3a8538742a6b2969286))).map Grid.toRows)
private def box13172_8_gram4_run32 : Option (Grid 12) := box13172_8_gram4_run32Rows.map Grid.ofRows
private theorem box13172_8_gram4_run32_eq : (box13172_8_gram4_run0.bind (run row13172Orientation.signs 32 0x8275829482548473875384539243427172418231432132404230213032a75387a29672b542b5a3b4537454b381a3b78387539243a27142713240213074baa9b893b8b3a832a75387b296a29642b5b385a3b45374a8b354b3b783a87387539243a271427140712170324074baa9b893b8b3a85387b29642b5b385a3b45374b25454b3b783a873875392437043321093b8b3a8b29642b5b385a3b45374a8b354b3a8739243427140712170321093b8b3a8538742a6b2969286)) = box13172_8_gram4_run32 := by decide +kernel

private def box13172_8_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram4_run32.bind (run row13172Orientation.signs 32 0x8275829482548473875384539243427172418231432132404230213032a75387a29672b542b5a3b4537454b381a3b78387539243a27142713240213074baa9b893b8b3a832a75387b296a29642b5b385a3b45374a8b354b3b783a87387539243a271427140712170324074baa9b893b8b3a85387b29642b5))).map Grid.toRows)
private def box13172_8_gram4_run64 : Option (Grid 12) := box13172_8_gram4_run64Rows.map Grid.ofRows
private theorem box13172_8_gram4_run64_eq : (box13172_8_gram4_run32.bind (run row13172Orientation.signs 32 0x8275829482548473875384539243427172418231432132404230213032a75387a29672b542b5a3b4537454b381a3b78387539243a27142713240213074baa9b893b8b3a832a75387b296a29642b5b385a3b45374a8b354b3b783a87387539243a271427140712170324074baa9b893b8b3a85387b29642b5)) = box13172_8_gram4_run64 := by decide +kernel

private def box13172_8_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram4_run64.bind (run row13172Orientation.signs 28 0x8275829482548473875384539243427172418231432132404230213032a75387a29672b542b5a3b4537454b381a3b78387539243a2714271))).map Grid.toRows)
private def box13172_8_gram4_run96 : Option (Grid 12) := box13172_8_gram4_run96Rows.map Grid.ofRows
private theorem box13172_8_gram4_run96_eq : (box13172_8_gram4_run64.bind (run row13172Orientation.signs 28 0x8275829482548473875384539243427172418231432132404230213032a75387a29672b542b5a3b4537454b381a3b78387539243a2714271)) = box13172_8_gram4_run96 := by decide +kernel

private theorem box13172_8_gram4_run : box13172_8_gram3_left.bind (run row13172Orientation.signs 124 0x8275829482548473875384539243427172418231432132404230213032a75387a29672b542b5a3b4537454b381a3b78387539243a27142713240213074baa9b893b8b3a832a75387b296a29642b5b385a3b45374a8b354b3b783a87387539243a271427140712170324074baa9b893b8b3a85387b29642b5b385a3b45374b25454b3b783a873875392437043321093b8b3a8b29642b5b385a3b45374a8b354b3a8739243427140712170321093b8b3a8538742a6b2969286a276b385a3b453748254a8b354b376a3a87387537043a27142714071217063b9b385a3b4537454b37043407193b863b8b3a8b385537470a35483a873a073a031) = box13172_8_gram4_run96 :=
  run_from_eq row13172Orientation.signs 32 92 0x8275829482548473875384539243427172418231432132404230213032a75387a29672b542b5a3b4537454b381a3b78387539243a27142713240213074baa9b893b8b3a832a75387b296a29642b5b385a3b45374a8b354b3b783a87387539243a271427140712170324074baa9b893b8b3a85387b29642b5b385a3b45374b25454b3b783a873875392437043321093b8b3a8b29642b5b385a3b45374a8b354b3a8739243427140712170321093b8b3a8538742a6b2969286a276b385a3b453748254a8b354b376a3a87387537043a27142714071217063b9b385a3b4537454b37043407193b863b8b3a8b385537470a35483a873a073a031 box13172_8_gram4_run0_eq (run_from_eq row13172Orientation.signs 32 60 0x8275829482548473875384539243427172418231432132404230213032a75387a29672b542b5a3b4537454b381a3b78387539243a27142713240213074baa9b893b8b3a832a75387b296a29642b5b385a3b45374a8b354b3b783a87387539243a271427140712170324074baa9b893b8b3a85387b29642b5b385a3b45374b25454b3b783a873875392437043321093b8b3a8b29642b5b385a3b45374a8b354b3a8739243427140712170321093b8b3a8538742a6b2969286 box13172_8_gram4_run32_eq (run_from_eq row13172Orientation.signs 32 28 0x8275829482548473875384539243427172418231432132404230213032a75387a29672b542b5a3b4537454b381a3b78387539243a27142713240213074baa9b893b8b3a832a75387b296a29642b5b385a3b45374a8b354b3b783a87387539243a271427140712170324074baa9b893b8b3a85387b29642b5 box13172_8_gram4_run64_eq (box13172_8_gram4_run96_eq)))

def box13172_8_gram4 : Tree 12 := .close 124 0x8275829482548473875384539243427172418231432132404230213032a75387a29672b542b5a3b4537454b381a3b78387539243a27142713240213074baa9b893b8b3a832a75387b296a29642b5b385a3b45374a8b354b3b783a87387539243a271427140712170324074baa9b893b8b3a85387b29642b5b385a3b45374b25454b3b783a873875392437043321093b8b3a8b29642b5b385a3b45374a8b354b3a8739243427140712170321093b8b3a8538742a6b2969286a276b385a3b453748254a8b354b376a3a87387537043a27142714071217063b9b385a3b4537454b37043407193b863b8b3a8b385537470a35483a873a073a031
private theorem box13172_8_gram4_checked : box13172_8_gram4.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box13172_8_gram4_run (by decide +kernel)

private def box13172_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram3_right.bind (run row13172Orientation.signs 32 0x60a892a6b29642b59243a0723240a9b892a6b296a29642b5a873875392433240a9b853a892a6b29642b5a574537454b3a873875392433240a9b8b3a7b29642b5537454b3b783a87387539243324053a8b3a792a6b29642b592433210a9b892a6b29642b5a574537454b3b783a87387539243a271427121703210a9b892a6b29642b5537454b3a873875392437043a2714271407121703210a9b853a8b3a792a642a6b296a296a574537454b3b783a873875392437043a2714271407121703210a9b853a8b3a792a642a6a29692868254b783a87387537043a271427140712170a574537454b370434071a9b853a8b3a7a574537454b3b783a8738753704393b8b3a853a8b385a574537470a35483a873a0738753))).map Grid.toRows)
private def box13172_8_gram5_run0 : Option (Grid 12) := box13172_8_gram5_run0Rows.map Grid.ofRows
private theorem box13172_8_gram5_run0_eq : (box13172_8_gram3_right.bind (run row13172Orientation.signs 32 0x60a892a6b29642b59243a0723240a9b892a6b296a29642b5a873875392433240a9b853a892a6b29642b5a574537454b3a873875392433240a9b8b3a7b29642b5537454b3b783a87387539243324053a8b3a792a6b29642b592433210a9b892a6b29642b5a574537454b3b783a87387539243a271427121703210a9b892a6b29642b5537454b3a873875392437043a2714271407121703210a9b853a8b3a792a642a6b296a296a574537454b3b783a873875392437043a2714271407121703210a9b853a8b3a792a642a6a29692868254b783a87387537043a271427140712170a574537454b370434071a9b853a8b3a7a574537454b3b783a8738753704393b8b3a853a8b385a574537470a35483a873a0738753)) = box13172_8_gram5_run0 := by decide +kernel

private def box13172_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram5_run0.bind (run row13172Orientation.signs 32 0x60a892a6b29642b59243a0723240a9b892a6b296a29642b5a873875392433240a9b853a892a6b29642b5a574537454b3a873875392433240a9b8b3a7b29642b5537454b3b783a87387539243324053a8b3a792a6b29642b592433210a9b892a6b29642b5a574537454b3b783a87387539243a271427121703210a9b892a6b29642b5537454b3a873875392437043a2714271407121703210a9b853a8b3a792a642a6b296a296a574537454b3b783a873875392437043a2714271407121703210a9b853a8b3a792a642a6a29692868254b783a873))).map Grid.toRows)
private def box13172_8_gram5_run32 : Option (Grid 12) := box13172_8_gram5_run32Rows.map Grid.ofRows
private theorem box13172_8_gram5_run32_eq : (box13172_8_gram5_run0.bind (run row13172Orientation.signs 32 0x60a892a6b29642b59243a0723240a9b892a6b296a29642b5a873875392433240a9b853a892a6b29642b5a574537454b3a873875392433240a9b8b3a7b29642b5537454b3b783a87387539243324053a8b3a792a6b29642b592433210a9b892a6b29642b5a574537454b3b783a87387539243a271427121703210a9b892a6b29642b5537454b3a873875392437043a2714271407121703210a9b853a8b3a792a642a6b296a296a574537454b3b783a873875392437043a2714271407121703210a9b853a8b3a792a642a6a29692868254b783a873)) = box13172_8_gram5_run32 := by decide +kernel

private def box13172_8_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram5_run32.bind (run row13172Orientation.signs 32 0x60a892a6b29642b59243a0723240a9b892a6b296a29642b5a873875392433240a9b853a892a6b29642b5a574537454b3a873875392433240a9b8b3a7b29642b5537454b3b783a87387539243324053a8b3a792a6b29642b592433210a9b892a6b29642b5a574537454b3b783a87387539243a271427121703210a9b892a6b29642b5537454b3a873875392437043a27142714071))).map Grid.toRows)
private def box13172_8_gram5_run64 : Option (Grid 12) := box13172_8_gram5_run64Rows.map Grid.ofRows
private theorem box13172_8_gram5_run64_eq : (box13172_8_gram5_run32.bind (run row13172Orientation.signs 32 0x60a892a6b29642b59243a0723240a9b892a6b296a29642b5a873875392433240a9b853a892a6b29642b5a574537454b3a873875392433240a9b8b3a7b29642b5537454b3b783a87387539243324053a8b3a792a6b29642b592433210a9b892a6b29642b5a574537454b3b783a87387539243a271427121703210a9b892a6b29642b5537454b3a873875392437043a27142714071)) = box13172_8_gram5_run64 := by decide +kernel

private def box13172_8_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram5_run64.bind (run row13172Orientation.signs 32 0x60a892a6b29642b59243a0723240a9b892a6b296a29642b5a873875392433240a9b853a892a6b29642b5a574537454b3a873875392433240a9b8b3a7b29642b5537454b3b783a87387539243324053a8b3a792a6))).map Grid.toRows)
private def box13172_8_gram5_run96 : Option (Grid 12) := box13172_8_gram5_run96Rows.map Grid.ofRows
private theorem box13172_8_gram5_run96_eq : (box13172_8_gram5_run64.bind (run row13172Orientation.signs 32 0x60a892a6b29642b59243a0723240a9b892a6b296a29642b5a873875392433240a9b853a892a6b29642b5a574537454b3a873875392433240a9b8b3a7b29642b5537454b3b783a87387539243324053a8b3a792a6)) = box13172_8_gram5_run96 := by decide +kernel

private def box13172_8_gram5_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram5_run96.bind (run row13172Orientation.signs 10 0x60a892a6b29642b59243a0723240a9b892a6b296))).map Grid.toRows)
private def box13172_8_gram5_run128 : Option (Grid 12) := box13172_8_gram5_run128Rows.map Grid.ofRows
private theorem box13172_8_gram5_run128_eq : (box13172_8_gram5_run96.bind (run row13172Orientation.signs 10 0x60a892a6b29642b59243a0723240a9b892a6b296)) = box13172_8_gram5_run128 := by decide +kernel

private theorem box13172_8_gram5_run : box13172_8_gram3_right.bind (run row13172Orientation.signs 138 0x60a892a6b29642b59243a0723240a9b892a6b296a29642b5a873875392433240a9b853a892a6b29642b5a574537454b3a873875392433240a9b8b3a7b29642b5537454b3b783a87387539243324053a8b3a792a6b29642b592433210a9b892a6b29642b5a574537454b3b783a87387539243a271427121703210a9b892a6b29642b5537454b3a873875392437043a2714271407121703210a9b853a8b3a792a642a6b296a296a574537454b3b783a873875392437043a2714271407121703210a9b853a8b3a792a642a6a29692868254b783a87387537043a271427140712170a574537454b370434071a9b853a8b3a7a574537454b3b783a8738753704393b8b3a853a8b385a574537470a35483a873a0738753) = box13172_8_gram5_run128 :=
  run_from_eq row13172Orientation.signs 32 106 0x60a892a6b29642b59243a0723240a9b892a6b296a29642b5a873875392433240a9b853a892a6b29642b5a574537454b3a873875392433240a9b8b3a7b29642b5537454b3b783a87387539243324053a8b3a792a6b29642b592433210a9b892a6b29642b5a574537454b3b783a87387539243a271427121703210a9b892a6b29642b5537454b3a873875392437043a2714271407121703210a9b853a8b3a792a642a6b296a296a574537454b3b783a873875392437043a2714271407121703210a9b853a8b3a792a642a6a29692868254b783a87387537043a271427140712170a574537454b370434071a9b853a8b3a7a574537454b3b783a8738753704393b8b3a853a8b385a574537470a35483a873a0738753 box13172_8_gram5_run0_eq (run_from_eq row13172Orientation.signs 32 74 0x60a892a6b29642b59243a0723240a9b892a6b296a29642b5a873875392433240a9b853a892a6b29642b5a574537454b3a873875392433240a9b8b3a7b29642b5537454b3b783a87387539243324053a8b3a792a6b29642b592433210a9b892a6b29642b5a574537454b3b783a87387539243a271427121703210a9b892a6b29642b5537454b3a873875392437043a2714271407121703210a9b853a8b3a792a642a6b296a296a574537454b3b783a873875392437043a2714271407121703210a9b853a8b3a792a642a6a29692868254b783a873 box13172_8_gram5_run32_eq (run_from_eq row13172Orientation.signs 32 42 0x60a892a6b29642b59243a0723240a9b892a6b296a29642b5a873875392433240a9b853a892a6b29642b5a574537454b3a873875392433240a9b8b3a7b29642b5537454b3b783a87387539243324053a8b3a792a6b29642b592433210a9b892a6b29642b5a574537454b3b783a87387539243a271427121703210a9b892a6b29642b5537454b3a873875392437043a27142714071 box13172_8_gram5_run64_eq (run_from_eq row13172Orientation.signs 32 10 0x60a892a6b29642b59243a0723240a9b892a6b296a29642b5a873875392433240a9b853a892a6b29642b5a574537454b3a873875392433240a9b8b3a7b29642b5537454b3b783a87387539243324053a8b3a792a6 box13172_8_gram5_run96_eq (box13172_8_gram5_run128_eq))))

private def box13172_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram5_run128 0 0 3 4 (44453937615318) false).map Grid.toRows)
private def box13172_8_gram5_left : Option (Grid 12) := box13172_8_gram5_leftRows.map Grid.ofRows
private theorem box13172_8_gram5_left_eq : splitChild? row13172Orientation.signs box13172_8_gram5_run128 0 0 3 4 (44453937615318) false = box13172_8_gram5_left := by decide +kernel

private def box13172_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram5_run128 0 0 3 4 (44453937615318) true).map Grid.toRows)
private def box13172_8_gram5_right : Option (Grid 12) := box13172_8_gram5_rightRows.map Grid.ofRows
private theorem box13172_8_gram5_right_eq : splitChild? row13172Orientation.signs box13172_8_gram5_run128 0 0 3 4 (44453937615318) true = box13172_8_gram5_right := by decide +kernel

private def box13172_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram5_left.bind (run row13172Orientation.signs 5 0x53845374548384738453))).map Grid.toRows)
private def box13172_8_gram6_run0 : Option (Grid 12) := box13172_8_gram6_run0Rows.map Grid.ofRows
private theorem box13172_8_gram6_run0_eq : (box13172_8_gram5_left.bind (run row13172Orientation.signs 5 0x53845374548384738453)) = box13172_8_gram6_run0 := by decide +kernel

private theorem box13172_8_gram6_run : box13172_8_gram5_left.bind (run row13172Orientation.signs 5 0x53845374548384738453) = box13172_8_gram6_run0 :=
  box13172_8_gram6_run0_eq

def box13172_8_gram6 : Tree 12 := .close 5 0x53845374548384738453
private theorem box13172_8_gram6_checked : box13172_8_gram6.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box13172_8_gram6_run (by decide +kernel)

private def box13172_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram5_right.bind (run row13172Orientation.signs 22 0x3294937497839342427097403240423032a7a29642b597859384847384539543924370439062704240313240))).map Grid.toRows)
private def box13172_8_gram7_run0 : Option (Grid 12) := box13172_8_gram7_run0Rows.map Grid.ofRows
private theorem box13172_8_gram7_run0_eq : (box13172_8_gram5_right.bind (run row13172Orientation.signs 22 0x3294937497839342427097403240423032a7a29642b597859384847384539543924370439062704240313240)) = box13172_8_gram7_run0 := by decide +kernel

private theorem box13172_8_gram7_run : box13172_8_gram5_right.bind (run row13172Orientation.signs 22 0x3294937497839342427097403240423032a7a29642b597859384847384539543924370439062704240313240) = box13172_8_gram7_run0 :=
  box13172_8_gram7_run0_eq

def box13172_8_gram7 : Tree 12 := .close 22 0x3294937497839342427097403240423032a7a29642b597859384847384539543924370439062704240313240
private theorem box13172_8_gram7_checked : box13172_8_gram7.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box13172_8_gram7_run (by decide +kernel)

def box13172_8_gram5 : Tree 12 := .split 138 0x60a892a6b29642b59243a0723240a9b892a6b296a29642b5a873875392433240a9b853a892a6b29642b5a574537454b3a873875392433240a9b8b3a7b29642b5537454b3b783a87387539243324053a8b3a792a6b29642b592433210a9b892a6b29642b5a574537454b3b783a87387539243a271427121703210a9b892a6b29642b5537454b3a873875392437043a2714271407121703210a9b853a8b3a792a642a6b296a296a574537454b3b783a873875392437043a2714271407121703210a9b853a8b3a792a642a6a29692868254b783a87387537043a271427140712170a574537454b370434071a9b853a8b3a7a574537454b3b783a8738753704393b8b3a853a8b385a574537470a35483a873a0738753 3 4 (44453937615318) box13172_8_gram6 box13172_8_gram7
private theorem box13172_8_gram5_checked : box13172_8_gram5.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box13172_8_gram5_run box13172_8_gram5_left_eq box13172_8_gram5_right_eq box13172_8_gram6_checked box13172_8_gram7_checked

def box13172_8_gram3 : Tree 12 := .split 18 0xa3b453745483b38553745483537454835374548384738753537453a7a574548384734031 3 10 (-161087311181854) box13172_8_gram4 box13172_8_gram5
private theorem box13172_8_gram3_checked : box13172_8_gram3.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box13172_8_gram3_run box13172_8_gram3_left_eq box13172_8_gram3_right_eq box13172_8_gram4_checked box13172_8_gram5_checked

private theorem box13172_8_gram8_run : box13172_8_gram2_right.bind (run row13172Orientation.signs 0 0x0) = box13172_8_gram2_right :=
  run_from_zero row13172Orientation.signs 0 box13172_8_gram2_right

private def box13172_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram2_right 0 0 3 10 (-155880858829426) false).map Grid.toRows)
private def box13172_8_gram8_left : Option (Grid 12) := box13172_8_gram8_leftRows.map Grid.ofRows
private theorem box13172_8_gram8_left_eq : splitChild? row13172Orientation.signs box13172_8_gram2_right 0 0 3 10 (-155880858829426) false = box13172_8_gram8_left := by decide +kernel

private def box13172_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram2_right 0 0 3 10 (-155880858829426) true).map Grid.toRows)
private def box13172_8_gram8_right : Option (Grid 12) := box13172_8_gram8_rightRows.map Grid.ofRows
private theorem box13172_8_gram8_right_eq : splitChild? row13172Orientation.signs box13172_8_gram2_right 0 0 3 10 (-155880858829426) true = box13172_8_gram8_right := by decide +kernel

private def box13172_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram8_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_8_gram9_run0 : Option (Grid 12) := box13172_8_gram9_run0Rows.map Grid.ofRows
private theorem box13172_8_gram9_run0_eq : (box13172_8_gram8_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_8_gram9_run0 := by decide +kernel

private theorem box13172_8_gram9_run : box13172_8_gram8_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_8_gram9_run0 :=
  box13172_8_gram9_run0_eq

def box13172_8_gram9 : Tree 12 := .close 1 0xa043
private theorem box13172_8_gram9_checked : box13172_8_gram9.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box13172_8_gram9_run (by decide +kernel)

private def box13172_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram8_right.bind (run row13172Orientation.signs 1 0x3270))).map Grid.toRows)
private def box13172_8_gram10_run0 : Option (Grid 12) := box13172_8_gram10_run0Rows.map Grid.ofRows
private theorem box13172_8_gram10_run0_eq : (box13172_8_gram8_right.bind (run row13172Orientation.signs 1 0x3270)) = box13172_8_gram10_run0 := by decide +kernel

private theorem box13172_8_gram10_run : box13172_8_gram8_right.bind (run row13172Orientation.signs 1 0x3270) = box13172_8_gram10_run0 :=
  box13172_8_gram10_run0_eq

private def box13172_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram10_run0 0 0 3 4 (88899744049770) false).map Grid.toRows)
private def box13172_8_gram10_left : Option (Grid 12) := box13172_8_gram10_leftRows.map Grid.ofRows
private theorem box13172_8_gram10_left_eq : splitChild? row13172Orientation.signs box13172_8_gram10_run0 0 0 3 4 (88899744049770) false = box13172_8_gram10_left := by decide +kernel

private def box13172_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram10_run0 0 0 3 4 (88899744049770) true).map Grid.toRows)
private def box13172_8_gram10_right : Option (Grid 12) := box13172_8_gram10_rightRows.map Grid.ofRows
private theorem box13172_8_gram10_right_eq : splitChild? row13172Orientation.signs box13172_8_gram10_run0 0 0 3 4 (88899744049770) true = box13172_8_gram10_right := by decide +kernel

private def box13172_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram10_left.bind (run row13172Orientation.signs 32 0x9042423140319240324042302130432032a792a642a6a296a27392439043906232406420a9b842b5a8b39243324093b860b8b3a7b29692868254a8738473b043b741b34142708740b14090b87043b04190414031))).map Grid.toRows)
private def box13172_8_gram11_run0 : Option (Grid 12) := box13172_8_gram11_run0Rows.map Grid.ofRows
private theorem box13172_8_gram11_run0_eq : (box13172_8_gram10_left.bind (run row13172Orientation.signs 32 0x9042423140319240324042302130432032a792a642a6a296a27392439043906232406420a9b842b5a8b39243324093b860b8b3a7b29692868254a8738473b043b741b34142708740b14090b87043b04190414031)) = box13172_8_gram11_run0 := by decide +kernel

private def box13172_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram11_run0.bind (run row13172Orientation.signs 10 0x9042423140319240324042302130432032a792a6))).map Grid.toRows)
private def box13172_8_gram11_run32 : Option (Grid 12) := box13172_8_gram11_run32Rows.map Grid.ofRows
private theorem box13172_8_gram11_run32_eq : (box13172_8_gram11_run0.bind (run row13172Orientation.signs 10 0x9042423140319240324042302130432032a792a6)) = box13172_8_gram11_run32 := by decide +kernel

private theorem box13172_8_gram11_run : box13172_8_gram10_left.bind (run row13172Orientation.signs 42 0x9042423140319240324042302130432032a792a642a6a296a27392439043906232406420a9b842b5a8b39243324093b860b8b3a7b29692868254a8738473b043b741b34142708740b14090b87043b04190414031) = box13172_8_gram11_run32 :=
  run_from_eq row13172Orientation.signs 32 10 0x9042423140319240324042302130432032a792a642a6a296a27392439043906232406420a9b842b5a8b39243324093b860b8b3a7b29692868254a8738473b043b741b34142708740b14090b87043b04190414031 box13172_8_gram11_run0_eq (box13172_8_gram11_run32_eq)

def box13172_8_gram11 : Tree 12 := .close 42 0x9042423140319240324042302130432032a792a642a6a296a27392439043906232406420a9b842b5a8b39243324093b860b8b3a7b29692868254a8738473b043b741b34142708740b14090b87043b04190414031
private theorem box13172_8_gram11_checked : box13172_8_gram11.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box13172_8_gram11_run (by decide +kernel)

private def box13172_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram10_right.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_8_gram12_run0 : Option (Grid 12) := box13172_8_gram12_run0Rows.map Grid.ofRows
private theorem box13172_8_gram12_run0_eq : (box13172_8_gram10_right.bind (run row13172Orientation.signs 1 0xa043)) = box13172_8_gram12_run0 := by decide +kernel

private theorem box13172_8_gram12_run : box13172_8_gram10_right.bind (run row13172Orientation.signs 1 0xa043) = box13172_8_gram12_run0 :=
  box13172_8_gram12_run0_eq

def box13172_8_gram12 : Tree 12 := .close 1 0xa043
private theorem box13172_8_gram12_checked : box13172_8_gram12.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box13172_8_gram12_run (by decide +kernel)

def box13172_8_gram10 : Tree 12 := .split 1 0x3270 3 4 (88899744049770) box13172_8_gram11 box13172_8_gram12
private theorem box13172_8_gram10_checked : box13172_8_gram10.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box13172_8_gram10_run box13172_8_gram10_left_eq box13172_8_gram10_right_eq box13172_8_gram11_checked box13172_8_gram12_checked

def box13172_8_gram8 : Tree 12 := .split 0 0x0 3 10 (-155880858829426) box13172_8_gram9 box13172_8_gram10
private theorem box13172_8_gram8_checked : box13172_8_gram8.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box13172_8_gram8_run box13172_8_gram8_left_eq box13172_8_gram8_right_eq box13172_8_gram9_checked box13172_8_gram10_checked

def box13172_8_gram2 : Tree 12 := .split 2 0x875353a7 3 4 (66676840832544) box13172_8_gram3 box13172_8_gram8
private theorem box13172_8_gram2_checked : box13172_8_gram2.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box13172_8_gram2_run box13172_8_gram2_left_eq box13172_8_gram2_right_eq box13172_8_gram3_checked box13172_8_gram8_checked

private theorem box13172_8_gram13_run : box13172_8_gram1_right.bind (run row13172Orientation.signs 0 0x0) = box13172_8_gram1_right :=
  run_from_zero row13172Orientation.signs 0 box13172_8_gram1_right

private def box13172_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram1_right 0 0 3 4 (66676840832544) false).map Grid.toRows)
private def box13172_8_gram13_left : Option (Grid 12) := box13172_8_gram13_leftRows.map Grid.ofRows
private theorem box13172_8_gram13_left_eq : splitChild? row13172Orientation.signs box13172_8_gram1_right 0 0 3 4 (66676840832544) false = box13172_8_gram13_left := by decide +kernel

private def box13172_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram1_right 0 0 3 4 (66676840832544) true).map Grid.toRows)
private def box13172_8_gram13_right : Option (Grid 12) := box13172_8_gram13_rightRows.map Grid.ofRows
private theorem box13172_8_gram13_right_eq : splitChild? row13172Orientation.signs box13172_8_gram1_right 0 0 3 4 (66676840832544) true = box13172_8_gram13_right := by decide +kernel

private def box13172_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram13_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13172_8_gram14_run0 : Option (Grid 12) := box13172_8_gram14_run0Rows.map Grid.ofRows
private theorem box13172_8_gram14_run0_eq : (box13172_8_gram13_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_8_gram14_run0 := by decide +kernel

private theorem box13172_8_gram14_run : box13172_8_gram13_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_8_gram14_run0 :=
  box13172_8_gram14_run0_eq

private def box13172_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram14_run0 0 0 3 10 (-76424757007964) false).map Grid.toRows)
private def box13172_8_gram14_left : Option (Grid 12) := box13172_8_gram14_leftRows.map Grid.ofRows
private theorem box13172_8_gram14_left_eq : splitChild? row13172Orientation.signs box13172_8_gram14_run0 0 0 3 10 (-76424757007964) false = box13172_8_gram14_left := by decide +kernel

private def box13172_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram14_run0 0 0 3 10 (-76424757007964) true).map Grid.toRows)
private def box13172_8_gram14_right : Option (Grid 12) := box13172_8_gram14_rightRows.map Grid.ofRows
private theorem box13172_8_gram14_right_eq : splitChild? row13172Orientation.signs box13172_8_gram14_run0 0 0 3 10 (-76424757007964) true = box13172_8_gram14_right := by decide +kernel

private def box13172_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram14_left.bind (run row13172Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box13172_8_gram15_run0 : Option (Grid 12) := box13172_8_gram15_run0Rows.map Grid.ofRows
private theorem box13172_8_gram15_run0_eq : (box13172_8_gram14_left.bind (run row13172Orientation.signs 1 0xb3a7)) = box13172_8_gram15_run0 := by decide +kernel

private theorem box13172_8_gram15_run : box13172_8_gram14_left.bind (run row13172Orientation.signs 1 0xb3a7) = box13172_8_gram15_run0 :=
  box13172_8_gram15_run0_eq

private def box13172_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram15_run0 0 0 3 4 (44453937615318) false).map Grid.toRows)
private def box13172_8_gram15_left : Option (Grid 12) := box13172_8_gram15_leftRows.map Grid.ofRows
private theorem box13172_8_gram15_left_eq : splitChild? row13172Orientation.signs box13172_8_gram15_run0 0 0 3 4 (44453937615318) false = box13172_8_gram15_left := by decide +kernel

private def box13172_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram15_run0 0 0 3 4 (44453937615318) true).map Grid.toRows)
private def box13172_8_gram15_right : Option (Grid 12) := box13172_8_gram15_rightRows.map Grid.ofRows
private theorem box13172_8_gram15_right_eq : splitChild? row13172Orientation.signs box13172_8_gram15_run0 0 0 3 4 (44453937615318) true = box13172_8_gram15_right := by decide +kernel

private def box13172_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram15_left.bind (run row13172Orientation.signs 8 0xb38484b384738730b3a47043b3414031))).map Grid.toRows)
private def box13172_8_gram16_run0 : Option (Grid 12) := box13172_8_gram16_run0Rows.map Grid.ofRows
private theorem box13172_8_gram16_run0_eq : (box13172_8_gram15_left.bind (run row13172Orientation.signs 8 0xb38484b384738730b3a47043b3414031)) = box13172_8_gram16_run0 := by decide +kernel

private theorem box13172_8_gram16_run : box13172_8_gram15_left.bind (run row13172Orientation.signs 8 0xb38484b384738730b3a47043b3414031) = box13172_8_gram16_run0 :=
  box13172_8_gram16_run0_eq

def box13172_8_gram16 : Tree 12 := .close 8 0xb38484b384738730b3a47043b3414031
private theorem box13172_8_gram16_checked : box13172_8_gram16.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box13172_8_gram16_run (by decide +kernel)

private def box13172_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram15_right.bind (run row13172Orientation.signs 13 0xa043a031a3b4b3a4b3a7b741b341b140b0a4a0737043a0414031))).map Grid.toRows)
private def box13172_8_gram17_run0 : Option (Grid 12) := box13172_8_gram17_run0Rows.map Grid.ofRows
private theorem box13172_8_gram17_run0_eq : (box13172_8_gram15_right.bind (run row13172Orientation.signs 13 0xa043a031a3b4b3a4b3a7b741b341b140b0a4a0737043a0414031)) = box13172_8_gram17_run0 := by decide +kernel

private theorem box13172_8_gram17_run : box13172_8_gram15_right.bind (run row13172Orientation.signs 13 0xa043a031a3b4b3a4b3a7b741b341b140b0a4a0737043a0414031) = box13172_8_gram17_run0 :=
  box13172_8_gram17_run0_eq

def box13172_8_gram17 : Tree 12 := .close 13 0xa043a031a3b4b3a4b3a7b741b341b140b0a4a0737043a0414031
private theorem box13172_8_gram17_checked : box13172_8_gram17.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box13172_8_gram17_run (by decide +kernel)

def box13172_8_gram15 : Tree 12 := .split 1 0xb3a7 3 4 (44453937615318) box13172_8_gram16 box13172_8_gram17
private theorem box13172_8_gram15_checked : box13172_8_gram15.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box13172_8_gram15_run box13172_8_gram15_left_eq box13172_8_gram15_right_eq box13172_8_gram16_checked box13172_8_gram17_checked

private def box13172_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram14_right.bind (run row13172Orientation.signs 5 0x7043703232a770a3a031))).map Grid.toRows)
private def box13172_8_gram18_run0 : Option (Grid 12) := box13172_8_gram18_run0Rows.map Grid.ofRows
private theorem box13172_8_gram18_run0_eq : (box13172_8_gram14_right.bind (run row13172Orientation.signs 5 0x7043703232a770a3a031)) = box13172_8_gram18_run0 := by decide +kernel

private theorem box13172_8_gram18_run : box13172_8_gram14_right.bind (run row13172Orientation.signs 5 0x7043703232a770a3a031) = box13172_8_gram18_run0 :=
  box13172_8_gram18_run0_eq

def box13172_8_gram18 : Tree 12 := .close 5 0x7043703232a770a3a031
private theorem box13172_8_gram18_checked : box13172_8_gram18.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box13172_8_gram18_run (by decide +kernel)

def box13172_8_gram14 : Tree 12 := .split 1 0x4031 3 10 (-76424757007964) box13172_8_gram15 box13172_8_gram18
private theorem box13172_8_gram14_checked : box13172_8_gram14.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box13172_8_gram14_run box13172_8_gram14_left_eq box13172_8_gram14_right_eq box13172_8_gram15_checked box13172_8_gram18_checked

private def box13172_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram13_right.bind (run row13172Orientation.signs 17 0x9041914393b893b663b8b341b1a7b741b1a7b741b340b140b0a4a031a0b4a0414031))).map Grid.toRows)
private def box13172_8_gram19_run0 : Option (Grid 12) := box13172_8_gram19_run0Rows.map Grid.ofRows
private theorem box13172_8_gram19_run0_eq : (box13172_8_gram13_right.bind (run row13172Orientation.signs 17 0x9041914393b893b663b8b341b1a7b741b1a7b741b340b140b0a4a031a0b4a0414031)) = box13172_8_gram19_run0 := by decide +kernel

private theorem box13172_8_gram19_run : box13172_8_gram13_right.bind (run row13172Orientation.signs 17 0x9041914393b893b663b8b341b1a7b741b1a7b741b340b140b0a4a031a0b4a0414031) = box13172_8_gram19_run0 :=
  box13172_8_gram19_run0_eq

private def box13172_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram19_run0 0 0 3 10 (-76424757007964) false).map Grid.toRows)
private def box13172_8_gram19_left : Option (Grid 12) := box13172_8_gram19_leftRows.map Grid.ofRows
private theorem box13172_8_gram19_left_eq : splitChild? row13172Orientation.signs box13172_8_gram19_run0 0 0 3 10 (-76424757007964) false = box13172_8_gram19_left := by decide +kernel

private def box13172_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram19_run0 0 0 3 10 (-76424757007964) true).map Grid.toRows)
private def box13172_8_gram19_right : Option (Grid 12) := box13172_8_gram19_rightRows.map Grid.ofRows
private theorem box13172_8_gram19_right_eq : splitChild? row13172Orientation.signs box13172_8_gram19_run0 0 0 3 10 (-76424757007964) true = box13172_8_gram19_right := by decide +kernel

private def box13172_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram19_left.bind (run row13172Orientation.signs 7 0xb1a74271b7412130b1a7b74132a0))).map Grid.toRows)
private def box13172_8_gram20_run0 : Option (Grid 12) := box13172_8_gram20_run0Rows.map Grid.ofRows
private theorem box13172_8_gram20_run0_eq : (box13172_8_gram19_left.bind (run row13172Orientation.signs 7 0xb1a74271b7412130b1a7b74132a0)) = box13172_8_gram20_run0 := by decide +kernel

private theorem box13172_8_gram20_run : box13172_8_gram19_left.bind (run row13172Orientation.signs 7 0xb1a74271b7412130b1a7b74132a0) = box13172_8_gram20_run0 :=
  box13172_8_gram20_run0_eq

private def box13172_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram20_run0 0 0 3 4 (88899744049770) false).map Grid.toRows)
private def box13172_8_gram20_left : Option (Grid 12) := box13172_8_gram20_leftRows.map Grid.ofRows
private theorem box13172_8_gram20_left_eq : splitChild? row13172Orientation.signs box13172_8_gram20_run0 0 0 3 4 (88899744049770) false = box13172_8_gram20_left := by decide +kernel

private def box13172_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_8_gram20_run0 0 0 3 4 (88899744049770) true).map Grid.toRows)
private def box13172_8_gram20_right : Option (Grid 12) := box13172_8_gram20_rightRows.map Grid.ofRows
private theorem box13172_8_gram20_right_eq : splitChild? row13172Orientation.signs box13172_8_gram20_run0 0 0 3 4 (88899744049770) true = box13172_8_gram20_right := by decide +kernel

private def box13172_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram20_left.bind (run row13172Orientation.signs 32 0xb75272a1a2612170a130612061a8709821a7a296a08672b5b275a0b4b7a46194809460949084a974a074a9b3978374837183a873b25387439143814380439062b352b052b34184908170217097409340b1a75374507454b3b78397837183874392438143804390627042743284907240324042b553749243904390625340324093b860b8b3a7b29642b550749243b741b34154803240b14093b8b29642969286507482548473b043b34164805480847042708740b14060b8b04370435043b3414031))).map Grid.toRows)
private def box13172_8_gram21_run0 : Option (Grid 12) := box13172_8_gram21_run0Rows.map Grid.ofRows
private theorem box13172_8_gram21_run0_eq : (box13172_8_gram20_left.bind (run row13172Orientation.signs 32 0xb75272a1a2612170a130612061a8709821a7a296a08672b5b275a0b4b7a46194809460949084a974a074a9b3978374837183a873b25387439143814380439062b352b052b34184908170217097409340b1a75374507454b3b78397837183874392438143804390627042743284907240324042b553749243904390625340324093b860b8b3a7b29642b550749243b741b34154803240b14093b8b29642969286507482548473b043b34164805480847042708740b14060b8b04370435043b3414031)) = box13172_8_gram21_run0 := by decide +kernel

private def box13172_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram21_run0.bind (run row13172Orientation.signs 32 0xb75272a1a2612170a130612061a8709821a7a296a08672b5b275a0b4b7a46194809460949084a974a074a9b3978374837183a873b25387439143814380439062b352b052b34184908170217097409340b1a75374507454b3b78397837183874392438143804390627042743284907240324042b553749243904390625340324093b8))).map Grid.toRows)
private def box13172_8_gram21_run32 : Option (Grid 12) := box13172_8_gram21_run32Rows.map Grid.ofRows
private theorem box13172_8_gram21_run32_eq : (box13172_8_gram21_run0.bind (run row13172Orientation.signs 32 0xb75272a1a2612170a130612061a8709821a7a296a08672b5b275a0b4b7a46194809460949084a974a074a9b3978374837183a873b25387439143814380439062b352b052b34184908170217097409340b1a75374507454b3b78397837183874392438143804390627042743284907240324042b553749243904390625340324093b8)) = box13172_8_gram21_run32 := by decide +kernel

private def box13172_8_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram21_run32.bind (run row13172Orientation.signs 32 0xb75272a1a2612170a130612061a8709821a7a296a08672b5b275a0b4b7a46194809460949084a974a074a9b3978374837183a873b25387439143814380439062b352))).map Grid.toRows)
private def box13172_8_gram21_run64 : Option (Grid 12) := box13172_8_gram21_run64Rows.map Grid.ofRows
private theorem box13172_8_gram21_run64_eq : (box13172_8_gram21_run32.bind (run row13172Orientation.signs 32 0xb75272a1a2612170a130612061a8709821a7a296a08672b5b275a0b4b7a46194809460949084a974a074a9b3978374837183a873b25387439143814380439062b352)) = box13172_8_gram21_run64 := by decide +kernel

private def box13172_8_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram21_run64.bind (run row13172Orientation.signs 1 0xb752))).map Grid.toRows)
private def box13172_8_gram21_run96 : Option (Grid 12) := box13172_8_gram21_run96Rows.map Grid.ofRows
private theorem box13172_8_gram21_run96_eq : (box13172_8_gram21_run64.bind (run row13172Orientation.signs 1 0xb752)) = box13172_8_gram21_run96 := by decide +kernel

private theorem box13172_8_gram21_run : box13172_8_gram20_left.bind (run row13172Orientation.signs 97 0xb75272a1a2612170a130612061a8709821a7a296a08672b5b275a0b4b7a46194809460949084a974a074a9b3978374837183a873b25387439143814380439062b352b052b34184908170217097409340b1a75374507454b3b78397837183874392438143804390627042743284907240324042b553749243904390625340324093b860b8b3a7b29642b550749243b741b34154803240b14093b8b29642969286507482548473b043b34164805480847042708740b14060b8b04370435043b3414031) = box13172_8_gram21_run96 :=
  run_from_eq row13172Orientation.signs 32 65 0xb75272a1a2612170a130612061a8709821a7a296a08672b5b275a0b4b7a46194809460949084a974a074a9b3978374837183a873b25387439143814380439062b352b052b34184908170217097409340b1a75374507454b3b78397837183874392438143804390627042743284907240324042b553749243904390625340324093b860b8b3a7b29642b550749243b741b34154803240b14093b8b29642969286507482548473b043b34164805480847042708740b14060b8b04370435043b3414031 box13172_8_gram21_run0_eq (run_from_eq row13172Orientation.signs 32 33 0xb75272a1a2612170a130612061a8709821a7a296a08672b5b275a0b4b7a46194809460949084a974a074a9b3978374837183a873b25387439143814380439062b352b052b34184908170217097409340b1a75374507454b3b78397837183874392438143804390627042743284907240324042b553749243904390625340324093b8 box13172_8_gram21_run32_eq (run_from_eq row13172Orientation.signs 32 1 0xb75272a1a2612170a130612061a8709821a7a296a08672b5b275a0b4b7a46194809460949084a974a074a9b3978374837183a873b25387439143814380439062b352 box13172_8_gram21_run64_eq (box13172_8_gram21_run96_eq)))

def box13172_8_gram21 : Tree 12 := .close 97 0xb75272a1a2612170a130612061a8709821a7a296a08672b5b275a0b4b7a46194809460949084a974a074a9b3978374837183a873b25387439143814380439062b352b052b34184908170217097409340b1a75374507454b3b78397837183874392438143804390627042743284907240324042b553749243904390625340324093b860b8b3a7b29642b550749243b741b34154803240b14093b8b29642969286507482548473b043b34164805480847042708740b14060b8b04370435043b3414031
private theorem box13172_8_gram21_checked : box13172_8_gram21.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box13172_8_gram21_run (by decide +kernel)

private def box13172_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram20_right.bind (run row13172Orientation.signs 32 0x76a1762121306120321061a821a7a29672b5b7a4b2a47193978374839243914381439172923142318490a980a940a84097409340324091402130a08642b5a0b460949783a87387439043804370439062849093409240324021406130642093b8b296b09642b5924391437143b04390439062b3414231403132402130b296924342313240213042b53240b296429684739243648042703240431093b860b8928682548473b0437043b341403142708740b14043107043403132a084704310a0414031431070434031))).map Grid.toRows)
private def box13172_8_gram22_run0 : Option (Grid 12) := box13172_8_gram22_run0Rows.map Grid.ofRows
private theorem box13172_8_gram22_run0_eq : (box13172_8_gram20_right.bind (run row13172Orientation.signs 32 0x76a1762121306120321061a821a7a29672b5b7a4b2a47193978374839243914381439172923142318490a980a940a84097409340324091402130a08642b5a0b460949783a87387439043804370439062849093409240324021406130642093b8b296b09642b5924391437143b04390439062b3414231403132402130b296924342313240213042b53240b296429684739243648042703240431093b860b8928682548473b0437043b341403142708740b14043107043403132a084704310a0414031431070434031)) = box13172_8_gram22_run0 := by decide +kernel

private def box13172_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram22_run0.bind (run row13172Orientation.signs 32 0x76a1762121306120321061a821a7a29672b5b7a4b2a47193978374839243914381439172923142318490a980a940a84097409340324091402130a08642b5a0b460949783a87387439043804370439062849093409240324021406130642093b8b296b09642b5924391437143b04390439062b3414231403132402130b296924342313240213042b5))).map Grid.toRows)
private def box13172_8_gram22_run32 : Option (Grid 12) := box13172_8_gram22_run32Rows.map Grid.ofRows
private theorem box13172_8_gram22_run32_eq : (box13172_8_gram22_run0.bind (run row13172Orientation.signs 32 0x76a1762121306120321061a821a7a29672b5b7a4b2a47193978374839243914381439172923142318490a980a940a84097409340324091402130a08642b5a0b460949783a87387439043804370439062849093409240324021406130642093b8b296b09642b5924391437143b04390439062b3414231403132402130b296924342313240213042b5)) = box13172_8_gram22_run32 := by decide +kernel

private def box13172_8_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram22_run32.bind (run row13172Orientation.signs 32 0x76a1762121306120321061a821a7a29672b5b7a4b2a47193978374839243914381439172923142318490a980a940a84097409340324091402130a08642b5a0b460949783a8738743))).map Grid.toRows)
private def box13172_8_gram22_run64 : Option (Grid 12) := box13172_8_gram22_run64Rows.map Grid.ofRows
private theorem box13172_8_gram22_run64_eq : (box13172_8_gram22_run32.bind (run row13172Orientation.signs 32 0x76a1762121306120321061a821a7a29672b5b7a4b2a47193978374839243914381439172923142318490a980a940a84097409340324091402130a08642b5a0b460949783a8738743)) = box13172_8_gram22_run64 := by decide +kernel

private def box13172_8_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram22_run64.bind (run row13172Orientation.signs 4 0x76a1762121306120))).map Grid.toRows)
private def box13172_8_gram22_run96 : Option (Grid 12) := box13172_8_gram22_run96Rows.map Grid.ofRows
private theorem box13172_8_gram22_run96_eq : (box13172_8_gram22_run64.bind (run row13172Orientation.signs 4 0x76a1762121306120)) = box13172_8_gram22_run96 := by decide +kernel

private theorem box13172_8_gram22_run : box13172_8_gram20_right.bind (run row13172Orientation.signs 100 0x76a1762121306120321061a821a7a29672b5b7a4b2a47193978374839243914381439172923142318490a980a940a84097409340324091402130a08642b5a0b460949783a87387439043804370439062849093409240324021406130642093b8b296b09642b5924391437143b04390439062b3414231403132402130b296924342313240213042b53240b296429684739243648042703240431093b860b8928682548473b0437043b341403142708740b14043107043403132a084704310a0414031431070434031) = box13172_8_gram22_run96 :=
  run_from_eq row13172Orientation.signs 32 68 0x76a1762121306120321061a821a7a29672b5b7a4b2a47193978374839243914381439172923142318490a980a940a84097409340324091402130a08642b5a0b460949783a87387439043804370439062849093409240324021406130642093b8b296b09642b5924391437143b04390439062b3414231403132402130b296924342313240213042b53240b296429684739243648042703240431093b860b8928682548473b0437043b341403142708740b14043107043403132a084704310a0414031431070434031 box13172_8_gram22_run0_eq (run_from_eq row13172Orientation.signs 32 36 0x76a1762121306120321061a821a7a29672b5b7a4b2a47193978374839243914381439172923142318490a980a940a84097409340324091402130a08642b5a0b460949783a87387439043804370439062849093409240324021406130642093b8b296b09642b5924391437143b04390439062b3414231403132402130b296924342313240213042b5 box13172_8_gram22_run32_eq (run_from_eq row13172Orientation.signs 32 4 0x76a1762121306120321061a821a7a29672b5b7a4b2a47193978374839243914381439172923142318490a980a940a84097409340324091402130a08642b5a0b460949783a8738743 box13172_8_gram22_run64_eq (box13172_8_gram22_run96_eq)))

def box13172_8_gram22 : Tree 12 := .close 100 0x76a1762121306120321061a821a7a29672b5b7a4b2a47193978374839243914381439172923142318490a980a940a84097409340324091402130a08642b5a0b460949783a87387439043804370439062849093409240324021406130642093b8b296b09642b5924391437143b04390439062b3414231403132402130b296924342313240213042b53240b296429684739243648042703240431093b860b8928682548473b0437043b341403142708740b14043107043403132a084704310a0414031431070434031
private theorem box13172_8_gram22_checked : box13172_8_gram22.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box13172_8_gram22_run (by decide +kernel)

def box13172_8_gram20 : Tree 12 := .split 7 0xb1a74271b7412130b1a7b74132a0 3 4 (88899744049770) box13172_8_gram21 box13172_8_gram22
private theorem box13172_8_gram20_checked : box13172_8_gram20.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box13172_8_gram20_run box13172_8_gram20_left_eq box13172_8_gram20_right_eq box13172_8_gram21_checked box13172_8_gram22_checked

private def box13172_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram19_right.bind (run row13172Orientation.signs 9 0xa36263a032a0a230a07370437032a03132a0))).map Grid.toRows)
private def box13172_8_gram23_run0 : Option (Grid 12) := box13172_8_gram23_run0Rows.map Grid.ofRows
private theorem box13172_8_gram23_run0_eq : (box13172_8_gram19_right.bind (run row13172Orientation.signs 9 0xa36263a032a0a230a07370437032a03132a0)) = box13172_8_gram23_run0 := by decide +kernel

private theorem box13172_8_gram23_run : box13172_8_gram19_right.bind (run row13172Orientation.signs 9 0xa36263a032a0a230a07370437032a03132a0) = box13172_8_gram23_run0 :=
  box13172_8_gram23_run0_eq

def box13172_8_gram23 : Tree 12 := .close 9 0xa36263a032a0a230a07370437032a03132a0
private theorem box13172_8_gram23_checked : box13172_8_gram23.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box13172_8_gram23_run (by decide +kernel)

def box13172_8_gram19 : Tree 12 := .split 17 0x9041914393b893b663b8b341b1a7b741b1a7b741b340b140b0a4a031a0b4a0414031 3 10 (-76424757007964) box13172_8_gram20 box13172_8_gram23
private theorem box13172_8_gram19_checked : box13172_8_gram19.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box13172_8_gram19_run box13172_8_gram19_left_eq box13172_8_gram19_right_eq box13172_8_gram20_checked box13172_8_gram23_checked

def box13172_8_gram13 : Tree 12 := .split 0 0x0 3 4 (66676840832544) box13172_8_gram14 box13172_8_gram19
private theorem box13172_8_gram13_checked : box13172_8_gram13.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box13172_8_gram13_run box13172_8_gram13_left_eq box13172_8_gram13_right_eq box13172_8_gram14_checked box13172_8_gram19_checked

def box13172_8_gram1 : Tree 12 := .split 7 0xa57454baa57454baa57454baa574 3 10 (-119987440105612) box13172_8_gram2 box13172_8_gram13
private theorem box13172_8_gram1_checked : box13172_8_gram1.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box13172_8_gram1_run box13172_8_gram1_left_eq box13172_8_gram1_right_eq box13172_8_gram2_checked box13172_8_gram13_checked

private def box13172_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_8_gram0_right.bind (run row13172Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13172_8_gram24_run0 : Option (Grid 12) := box13172_8_gram24_run0Rows.map Grid.ofRows
private theorem box13172_8_gram24_run0_eq : (box13172_8_gram0_right.bind (run row13172Orientation.signs 1 0x3041)) = box13172_8_gram24_run0 := by decide +kernel

private theorem box13172_8_gram24_run : box13172_8_gram0_right.bind (run row13172Orientation.signs 1 0x3041) = box13172_8_gram24_run0 :=
  box13172_8_gram24_run0_eq

def box13172_8_gram24 : Tree 12 := .close 1 0x3041
private theorem box13172_8_gram24_checked : box13172_8_gram24.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box13172_8_gram24_run (by decide +kernel)

def box13172_8_gram0 : Tree 12 := .split 12 0xb08686b964b942a7a9b642a6a276b085b7a2a3726372a072 3 4 (111122647266996) box13172_8_gram1 box13172_8_gram24
private theorem box13172_8_gram0_checked : box13172_8_gram0.checkToFrom row13172Orientation.signs (fun _ => false) box13172_8_start = true :=
  Tree.checkToFrom_split_eq box13172_8_gram0_run box13172_8_gram0_left_eq box13172_8_gram0_right_eq box13172_8_gram1_checked box13172_8_gram24_checked

def box13172_8 : CoherenceTree 12 := .box box13172_8_gram0

theorem box13172_8_checked : box13172_8.withAngles row13172Pattern row13172Orientation.signs row13172Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13172Pattern) (s := row13172Orientation.signs) (cuts := row13172Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box13172_8_gram0)
    box13172_8_start_eq box13172_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
