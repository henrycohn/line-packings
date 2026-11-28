module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box04.Bounds

/-! # Gram checks for row 23068 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram0_right.bind (run row23068Orientation.signs 4 0x21303210ba815021))).map Grid.toRows)
private def box23068_4_gram28_run0 : Option (Grid 12) := box23068_4_gram28_run0Rows.map Grid.ofRows
private theorem box23068_4_gram28_run0_eq : (box23068_4_gram0_right.bind (run row23068Orientation.signs 4 0x21303210ba815021)) = box23068_4_gram28_run0 := by decide +kernel

private theorem box23068_4_gram28_run : box23068_4_gram0_right.bind (run row23068Orientation.signs 4 0x21303210ba815021) = box23068_4_gram28_run0 :=
  box23068_4_gram28_run0_eq

private def box23068_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram28_run0 0 0 0 5 (162541575969715) false).map Grid.toRows)
private def box23068_4_gram28_left : Option (Grid 12) := box23068_4_gram28_leftRows.map Grid.ofRows
private theorem box23068_4_gram28_left_eq : splitChild? row23068Orientation.signs box23068_4_gram28_run0 0 0 0 5 (162541575969715) false = box23068_4_gram28_left := by decide +kernel

private def box23068_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram28_run0 0 0 0 5 (162541575969715) true).map Grid.toRows)
private def box23068_4_gram28_right : Option (Grid 12) := box23068_4_gram28_rightRows.map Grid.ofRows
private theorem box23068_4_gram28_right_eq : splitChild? row23068Orientation.signs box23068_4_gram28_run0 0 0 0 5 (162541575969715) true = box23068_4_gram28_right := by decide +kernel

private def box23068_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram28_left.bind (run row23068Orientation.signs 18 0x81b585315320321081b58531213053203210215021303210502121502130321050212150))).map Grid.toRows)
private def box23068_4_gram29_run0 : Option (Grid 12) := box23068_4_gram29_run0Rows.map Grid.ofRows
private theorem box23068_4_gram29_run0_eq : (box23068_4_gram28_left.bind (run row23068Orientation.signs 18 0x81b585315320321081b58531213053203210215021303210502121502130321050212150)) = box23068_4_gram29_run0 := by decide +kernel

private theorem box23068_4_gram29_run : box23068_4_gram28_left.bind (run row23068Orientation.signs 18 0x81b585315320321081b58531213053203210215021303210502121502130321050212150) = box23068_4_gram29_run0 :=
  box23068_4_gram29_run0_eq

def box23068_4_gram29 : Tree 12 := .close 18 0x81b585315320321081b58531213053203210215021303210502121502130321050212150
private theorem box23068_4_gram29_checked : box23068_4_gram29.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box23068_4_gram29_run (by decide +kernel)

private def box23068_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram28_right.bind (run row23068Orientation.signs 9 0x917371322130321021532130321021535310))).map Grid.toRows)
private def box23068_4_gram30_run0 : Option (Grid 12) := box23068_4_gram30_run0Rows.map Grid.ofRows
private theorem box23068_4_gram30_run0_eq : (box23068_4_gram28_right.bind (run row23068Orientation.signs 9 0x917371322130321021532130321021535310)) = box23068_4_gram30_run0 := by decide +kernel

private theorem box23068_4_gram30_run : box23068_4_gram28_right.bind (run row23068Orientation.signs 9 0x917371322130321021532130321021535310) = box23068_4_gram30_run0 :=
  box23068_4_gram30_run0_eq

private def box23068_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram30_run0 0 0 1 11 (110007172307814) false).map Grid.toRows)
private def box23068_4_gram30_left : Option (Grid 12) := box23068_4_gram30_leftRows.map Grid.ofRows
private theorem box23068_4_gram30_left_eq : splitChild? row23068Orientation.signs box23068_4_gram30_run0 0 0 1 11 (110007172307814) false = box23068_4_gram30_left := by decide +kernel

private def box23068_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram30_run0 0 0 1 11 (110007172307814) true).map Grid.toRows)
private def box23068_4_gram30_right : Option (Grid 12) := box23068_4_gram30_rightRows.map Grid.ofRows
private theorem box23068_4_gram30_right_eq : splitChild? row23068Orientation.signs box23068_4_gram30_run0 0 0 1 11 (110007172307814) true = box23068_4_gram30_right := by decide +kernel

private theorem box23068_4_gram31_run : box23068_4_gram30_left.bind (run row23068Orientation.signs 0 0x0) = box23068_4_gram30_left :=
  run_from_zero row23068Orientation.signs 0 box23068_4_gram30_left

private def box23068_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram30_left 0 0 0 5 (184088319321446) false).map Grid.toRows)
private def box23068_4_gram31_left : Option (Grid 12) := box23068_4_gram31_leftRows.map Grid.ofRows
private theorem box23068_4_gram31_left_eq : splitChild? row23068Orientation.signs box23068_4_gram30_left 0 0 0 5 (184088319321446) false = box23068_4_gram31_left := by decide +kernel

private def box23068_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram30_left 0 0 0 5 (184088319321446) true).map Grid.toRows)
private def box23068_4_gram31_right : Option (Grid 12) := box23068_4_gram31_rightRows.map Grid.ofRows
private theorem box23068_4_gram31_right_eq : splitChild? row23068Orientation.signs box23068_4_gram30_left 0 0 0 5 (184088319321446) true = box23068_4_gram31_right := by decide +kernel

private def box23068_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram31_left.bind (run row23068Orientation.signs 32 0x213032107094a18421537032406161b064904390b4607460916084302130321061b52153b7526052763275324061b25161b0649021306510321061b5215360526510321061b56352605265b061b021303210b05121505310))).map Grid.toRows)
private def box23068_4_gram32_run0 : Option (Grid 12) := box23068_4_gram32_run0Rows.map Grid.ofRows
private theorem box23068_4_gram32_run0_eq : (box23068_4_gram31_left.bind (run row23068Orientation.signs 32 0x213032107094a18421537032406161b064904390b4607460916084302130321061b52153b7526052763275324061b25161b0649021306510321061b5215360526510321061b56352605265b061b021303210b05121505310)) = box23068_4_gram32_run0 := by decide +kernel

private def box23068_4_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram32_run0.bind (run row23068Orientation.signs 12 0x213032107094a18421537032406161b064904390b4607460))).map Grid.toRows)
private def box23068_4_gram32_run32 : Option (Grid 12) := box23068_4_gram32_run32Rows.map Grid.ofRows
private theorem box23068_4_gram32_run32_eq : (box23068_4_gram32_run0.bind (run row23068Orientation.signs 12 0x213032107094a18421537032406161b064904390b4607460)) = box23068_4_gram32_run32 := by decide +kernel

private theorem box23068_4_gram32_run : box23068_4_gram31_left.bind (run row23068Orientation.signs 44 0x213032107094a18421537032406161b064904390b4607460916084302130321061b52153b7526052763275324061b25161b0649021306510321061b5215360526510321061b56352605265b061b021303210b05121505310) = box23068_4_gram32_run32 :=
  run_from_eq row23068Orientation.signs 32 12 0x213032107094a18421537032406161b064904390b4607460916084302130321061b52153b7526052763275324061b25161b0649021306510321061b5215360526510321061b56352605265b061b021303210b05121505310 box23068_4_gram32_run0_eq (box23068_4_gram32_run32_eq)

private def box23068_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram32_run32 0 0 1 11 (95083181855907) false).map Grid.toRows)
private def box23068_4_gram32_left : Option (Grid 12) := box23068_4_gram32_leftRows.map Grid.ofRows
private theorem box23068_4_gram32_left_eq : splitChild? row23068Orientation.signs box23068_4_gram32_run32 0 0 1 11 (95083181855907) false = box23068_4_gram32_left := by decide +kernel

private def box23068_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram32_run32 0 0 1 11 (95083181855907) true).map Grid.toRows)
private def box23068_4_gram32_right : Option (Grid 12) := box23068_4_gram32_rightRows.map Grid.ofRows
private theorem box23068_4_gram32_right_eq : splitChild? row23068Orientation.signs box23068_4_gram32_run32 0 0 1 11 (95083181855907) true = box23068_4_gram32_right := by decide +kernel

private def box23068_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram32_left.bind (run row23068Orientation.signs 32 0x71a4a174a164a1737132a6b174b1b781ba71b4713271b7517321a3b874a884a781a471a487a3a13287b174b1ba71b3718461b7516490a3b8b7a8a1b5a1b471a487a3a573a273a132ba71b371b7514051b460a3b8b7a8a1b5a1b4719487a3a573a27374b154b1a581ba71b371b75140516490b460a6b8a3b8b7a8a1b4719487a374b154b1ba71b75140516490b460a3b8b7a8a1b4719487a374b154b1ba714061b7516490b460a3b8b7a87194a18486b174b1ba7184614061b75191b061b0b960b4608430b310b7a861b57194a18487537532713286b185b184b1b0517460764021303210))).map Grid.toRows)
private def box23068_4_gram33_run0 : Option (Grid 12) := box23068_4_gram33_run0Rows.map Grid.ofRows
private theorem box23068_4_gram33_run0_eq : (box23068_4_gram32_left.bind (run row23068Orientation.signs 32 0x71a4a174a164a1737132a6b174b1b781ba71b4713271b7517321a3b874a884a781a471a487a3a13287b174b1ba71b3718461b7516490a3b8b7a8a1b5a1b471a487a3a573a273a132ba71b371b7514051b460a3b8b7a8a1b5a1b4719487a3a573a27374b154b1a581ba71b371b75140516490b460a6b8a3b8b7a8a1b4719487a374b154b1ba71b75140516490b460a3b8b7a8a1b4719487a374b154b1ba714061b7516490b460a3b8b7a87194a18486b174b1ba7184614061b75191b061b0b960b4608430b310b7a861b57194a18487537532713286b185b184b1b0517460764021303210)) = box23068_4_gram33_run0 := by decide +kernel

private def box23068_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram33_run0.bind (run row23068Orientation.signs 32 0x71a4a174a164a1737132a6b174b1b781ba71b4713271b7517321a3b874a884a781a471a487a3a13287b174b1ba71b3718461b7516490a3b8b7a8a1b5a1b471a487a3a573a273a132ba71b371b7514051b460a3b8b7a8a1b5a1b4719487a3a573a27374b154b1a581ba71b371b75140516490b460a6b8a3b8b7a8a1b4719487a374b154b1ba71b75140516490b460a3b8b7a8a1b4719487a374b154b1ba714061b7516490))).map Grid.toRows)
private def box23068_4_gram33_run32 : Option (Grid 12) := box23068_4_gram33_run32Rows.map Grid.ofRows
private theorem box23068_4_gram33_run32_eq : (box23068_4_gram33_run0.bind (run row23068Orientation.signs 32 0x71a4a174a164a1737132a6b174b1b781ba71b4713271b7517321a3b874a884a781a471a487a3a13287b174b1ba71b3718461b7516490a3b8b7a8a1b5a1b471a487a3a573a273a132ba71b371b7514051b460a3b8b7a8a1b5a1b4719487a3a573a27374b154b1a581ba71b371b75140516490b460a6b8a3b8b7a8a1b4719487a374b154b1ba71b75140516490b460a3b8b7a8a1b4719487a374b154b1ba714061b7516490)) = box23068_4_gram33_run32 := by decide +kernel

private def box23068_4_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram33_run32.bind (run row23068Orientation.signs 32 0x71a4a174a164a1737132a6b174b1b781ba71b4713271b7517321a3b874a884a781a471a487a3a13287b174b1ba71b3718461b7516490a3b8b7a8a1b5a1b471a487a3a573a273a132ba71b371b7514051b460a3b8b7a8a1b5a1b4719487a3a573a27374b1))).map Grid.toRows)
private def box23068_4_gram33_run64 : Option (Grid 12) := box23068_4_gram33_run64Rows.map Grid.ofRows
private theorem box23068_4_gram33_run64_eq : (box23068_4_gram33_run32.bind (run row23068Orientation.signs 32 0x71a4a174a164a1737132a6b174b1b781ba71b4713271b7517321a3b874a884a781a471a487a3a13287b174b1ba71b3718461b7516490a3b8b7a8a1b5a1b471a487a3a573a273a132ba71b371b7514051b460a3b8b7a8a1b5a1b4719487a3a573a27374b1)) = box23068_4_gram33_run64 := by decide +kernel

private def box23068_4_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram33_run64.bind (run row23068Orientation.signs 18 0x71a4a174a164a1737132a6b174b1b781ba71b4713271b7517321a3b874a884a781a471a4))).map Grid.toRows)
private def box23068_4_gram33_run96 : Option (Grid 12) := box23068_4_gram33_run96Rows.map Grid.ofRows
private theorem box23068_4_gram33_run96_eq : (box23068_4_gram33_run64.bind (run row23068Orientation.signs 18 0x71a4a174a164a1737132a6b174b1b781ba71b4713271b7517321a3b874a884a781a471a4)) = box23068_4_gram33_run96 := by decide +kernel

private theorem box23068_4_gram33_run : box23068_4_gram32_left.bind (run row23068Orientation.signs 114 0x71a4a174a164a1737132a6b174b1b781ba71b4713271b7517321a3b874a884a781a471a487a3a13287b174b1ba71b3718461b7516490a3b8b7a8a1b5a1b471a487a3a573a273a132ba71b371b7514051b460a3b8b7a8a1b5a1b4719487a3a573a27374b154b1a581ba71b371b75140516490b460a6b8a3b8b7a8a1b4719487a374b154b1ba71b75140516490b460a3b8b7a8a1b4719487a374b154b1ba714061b7516490b460a3b8b7a87194a18486b174b1ba7184614061b75191b061b0b960b4608430b310b7a861b57194a18487537532713286b185b184b1b0517460764021303210) = box23068_4_gram33_run96 :=
  run_from_eq row23068Orientation.signs 32 82 0x71a4a174a164a1737132a6b174b1b781ba71b4713271b7517321a3b874a884a781a471a487a3a13287b174b1ba71b3718461b7516490a3b8b7a8a1b5a1b471a487a3a573a273a132ba71b371b7514051b460a3b8b7a8a1b5a1b4719487a3a573a27374b154b1a581ba71b371b75140516490b460a6b8a3b8b7a8a1b4719487a374b154b1ba71b75140516490b460a3b8b7a8a1b4719487a374b154b1ba714061b7516490b460a3b8b7a87194a18486b174b1ba7184614061b75191b061b0b960b4608430b310b7a861b57194a18487537532713286b185b184b1b0517460764021303210 box23068_4_gram33_run0_eq (run_from_eq row23068Orientation.signs 32 50 0x71a4a174a164a1737132a6b174b1b781ba71b4713271b7517321a3b874a884a781a471a487a3a13287b174b1ba71b3718461b7516490a3b8b7a8a1b5a1b471a487a3a573a273a132ba71b371b7514051b460a3b8b7a8a1b5a1b4719487a3a573a27374b154b1a581ba71b371b75140516490b460a6b8a3b8b7a8a1b4719487a374b154b1ba71b75140516490b460a3b8b7a8a1b4719487a374b154b1ba714061b7516490 box23068_4_gram33_run32_eq (run_from_eq row23068Orientation.signs 32 18 0x71a4a174a164a1737132a6b174b1b781ba71b4713271b7517321a3b874a884a781a471a487a3a13287b174b1ba71b3718461b7516490a3b8b7a8a1b5a1b471a487a3a573a273a132ba71b371b7514051b460a3b8b7a8a1b5a1b4719487a3a573a27374b1 box23068_4_gram33_run64_eq (box23068_4_gram33_run96_eq)))

def box23068_4_gram33 : Tree 12 := .close 114 0x71a4a174a164a1737132a6b174b1b781ba71b4713271b7517321a3b874a884a781a471a487a3a13287b174b1ba71b3718461b7516490a3b8b7a8a1b5a1b471a487a3a573a273a132ba71b371b7514051b460a3b8b7a8a1b5a1b4719487a3a573a27374b154b1a581ba71b371b75140516490b460a6b8a3b8b7a8a1b4719487a374b154b1ba71b75140516490b460a3b8b7a8a1b4719487a374b154b1ba714061b7516490b460a3b8b7a87194a18486b174b1ba7184614061b75191b061b0b960b4608430b310b7a861b57194a18487537532713286b185b184b1b0517460764021303210
private theorem box23068_4_gram33_checked : box23068_4_gram33.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box23068_4_gram33_run (by decide +kernel)

private def box23068_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram32_right.bind (run row23068Orientation.signs 32 0x81b585a4a5737532a5b1ba81a581ba7154707320a3b87094a174a164a6b1ba71b3718461b7514051749064905470b7a871947094a164a6b154b1ba714061b751745164905470b460a6b87194709486b174b154b1ba714061b75161b06490b4609160b7a861b5719487537532713285b1ba814061b05161b07460))).map Grid.toRows)
private def box23068_4_gram34_run0 : Option (Grid 12) := box23068_4_gram34_run0Rows.map Grid.ofRows
private theorem box23068_4_gram34_run0_eq : (box23068_4_gram32_right.bind (run row23068Orientation.signs 32 0x81b585a4a5737532a5b1ba81a581ba7154707320a3b87094a174a164a6b1ba71b3718461b7514051749064905470b7a871947094a164a6b154b1ba714061b751745164905470b460a6b87194709486b174b154b1ba714061b75161b06490b4609160b7a861b5719487537532713285b1ba814061b05161b07460)) = box23068_4_gram34_run0 := by decide +kernel

private def box23068_4_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram34_run0.bind (run row23068Orientation.signs 29 0x81b585a4a5737532a5b1ba81a581ba7154707320a3b87094a174a164a6b1ba71b3718461b7514051749064905470b7a871947094a164a6b154b1))).map Grid.toRows)
private def box23068_4_gram34_run32 : Option (Grid 12) := box23068_4_gram34_run32Rows.map Grid.ofRows
private theorem box23068_4_gram34_run32_eq : (box23068_4_gram34_run0.bind (run row23068Orientation.signs 29 0x81b585a4a5737532a5b1ba81a581ba7154707320a3b87094a174a164a6b1ba71b3718461b7514051749064905470b7a871947094a164a6b154b1)) = box23068_4_gram34_run32 := by decide +kernel

private theorem box23068_4_gram34_run : box23068_4_gram32_right.bind (run row23068Orientation.signs 61 0x81b585a4a5737532a5b1ba81a581ba7154707320a3b87094a174a164a6b1ba71b3718461b7514051749064905470b7a871947094a164a6b154b1ba714061b751745164905470b460a6b87194709486b174b154b1ba714061b75161b06490b4609160b7a861b5719487537532713285b1ba814061b05161b07460) = box23068_4_gram34_run32 :=
  run_from_eq row23068Orientation.signs 32 29 0x81b585a4a5737532a5b1ba81a581ba7154707320a3b87094a174a164a6b1ba71b3718461b7514051749064905470b7a871947094a164a6b154b1ba714061b751745164905470b460a6b87194709486b174b154b1ba714061b75161b06490b4609160b7a861b5719487537532713285b1ba814061b05161b07460 box23068_4_gram34_run0_eq (box23068_4_gram34_run32_eq)

def box23068_4_gram34 : Tree 12 := .close 61 0x81b585a4a5737532a5b1ba81a581ba7154707320a3b87094a174a164a6b1ba71b3718461b7514051749064905470b7a871947094a164a6b154b1ba714061b751745164905470b460a6b87194709486b174b154b1ba714061b75161b06490b4609160b7a861b5719487537532713285b1ba814061b05161b07460
private theorem box23068_4_gram34_checked : box23068_4_gram34.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box23068_4_gram34_run (by decide +kernel)

def box23068_4_gram32 : Tree 12 := .split 44 0x213032107094a18421537032406161b064904390b4607460916084302130321061b52153b7526052763275324061b25161b0649021306510321061b5215360526510321061b56352605265b061b021303210b05121505310 1 11 (95083181855907) box23068_4_gram33 box23068_4_gram34
private theorem box23068_4_gram32_checked : box23068_4_gram32.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box23068_4_gram32_run box23068_4_gram32_left_eq box23068_4_gram32_right_eq box23068_4_gram33_checked box23068_4_gram34_checked

private def box23068_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram31_right.bind (run row23068Orientation.signs 9 0x753271323210215342103210215321505310))).map Grid.toRows)
private def box23068_4_gram35_run0 : Option (Grid 12) := box23068_4_gram35_run0Rows.map Grid.ofRows
private theorem box23068_4_gram35_run0_eq : (box23068_4_gram31_right.bind (run row23068Orientation.signs 9 0x753271323210215342103210215321505310)) = box23068_4_gram35_run0 := by decide +kernel

private theorem box23068_4_gram35_run : box23068_4_gram31_right.bind (run row23068Orientation.signs 9 0x753271323210215342103210215321505310) = box23068_4_gram35_run0 :=
  box23068_4_gram35_run0_eq

private def box23068_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram35_run0 0 0 1 11 (95083181855907) false).map Grid.toRows)
private def box23068_4_gram35_left : Option (Grid 12) := box23068_4_gram35_leftRows.map Grid.ofRows
private theorem box23068_4_gram35_left_eq : splitChild? row23068Orientation.signs box23068_4_gram35_run0 0 0 1 11 (95083181855907) false = box23068_4_gram35_left := by decide +kernel

private def box23068_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram35_run0 0 0 1 11 (95083181855907) true).map Grid.toRows)
private def box23068_4_gram35_right : Option (Grid 12) := box23068_4_gram35_rightRows.map Grid.ofRows
private theorem box23068_4_gram35_right_eq : splitChild? row23068Orientation.signs box23068_4_gram35_run0 0 0 1 11 (95083181855907) true = box23068_4_gram35_right := by decide +kernel

private def box23068_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram35_left.bind (run row23068Orientation.signs 21 0x7194745171947451719474607632a184635284b154b1b78165b091b0b490b960b4608430875385b1b051))).map Grid.toRows)
private def box23068_4_gram36_run0 : Option (Grid 12) := box23068_4_gram36_run0Rows.map Grid.ofRows
private theorem box23068_4_gram36_run0_eq : (box23068_4_gram35_left.bind (run row23068Orientation.signs 21 0x7194745171947451719474607632a184635284b154b1b78165b091b0b490b960b4608430875385b1b051)) = box23068_4_gram36_run0 := by decide +kernel

private theorem box23068_4_gram36_run : box23068_4_gram35_left.bind (run row23068Orientation.signs 21 0x7194745171947451719474607632a184635284b154b1b78165b091b0b490b960b4608430875385b1b051) = box23068_4_gram36_run0 :=
  box23068_4_gram36_run0_eq

private def box23068_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram36_run0 0 0 0 5 (194861690997311) false).map Grid.toRows)
private def box23068_4_gram36_left : Option (Grid 12) := box23068_4_gram36_leftRows.map Grid.ofRows
private theorem box23068_4_gram36_left_eq : splitChild? row23068Orientation.signs box23068_4_gram36_run0 0 0 0 5 (194861690997311) false = box23068_4_gram36_left := by decide +kernel

private def box23068_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram36_run0 0 0 0 5 (194861690997311) true).map Grid.toRows)
private def box23068_4_gram36_right : Option (Grid 12) := box23068_4_gram36_rightRows.map Grid.ofRows
private theorem box23068_4_gram36_right_eq : splitChild? row23068Orientation.signs box23068_4_gram36_run0 0 0 0 5 (194861690997311) true = box23068_4_gram36_right := by decide +kernel

private def box23068_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram36_left.bind (run row23068Orientation.signs 32 0xa14343a2a342a142a132423143214390a3b8a2734273745354b1ba71b4714371b75140517321432143b0a3b8b7a842977194a18487537532713284b174b154b1ba71b75192314231b4904390b460843032107194b7538053753271327451b351b05180514051325021505310))).map Grid.toRows)
private def box23068_4_gram37_run0 : Option (Grid 12) := box23068_4_gram37_run0Rows.map Grid.ofRows
private theorem box23068_4_gram37_run0_eq : (box23068_4_gram36_left.bind (run row23068Orientation.signs 32 0xa14343a2a342a142a132423143214390a3b8a2734273745354b1ba71b4714371b75140517321432143b0a3b8b7a842977194a18487537532713284b174b154b1ba71b75192314231b4904390b460843032107194b7538053753271327451b351b05180514051325021505310)) = box23068_4_gram37_run0 := by decide +kernel

private def box23068_4_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram37_run0.bind (run row23068Orientation.signs 22 0xa14343a2a342a142a132423143214390a3b8a2734273745354b1ba71b4714371b75140517321432143b0a3b8))).map Grid.toRows)
private def box23068_4_gram37_run32 : Option (Grid 12) := box23068_4_gram37_run32Rows.map Grid.ofRows
private theorem box23068_4_gram37_run32_eq : (box23068_4_gram37_run0.bind (run row23068Orientation.signs 22 0xa14343a2a342a142a132423143214390a3b8a2734273745354b1ba71b4714371b75140517321432143b0a3b8)) = box23068_4_gram37_run32 := by decide +kernel

private theorem box23068_4_gram37_run : box23068_4_gram36_left.bind (run row23068Orientation.signs 54 0xa14343a2a342a142a132423143214390a3b8a2734273745354b1ba71b4714371b75140517321432143b0a3b8b7a842977194a18487537532713284b174b154b1ba71b75192314231b4904390b460843032107194b7538053753271327451b351b05180514051325021505310) = box23068_4_gram37_run32 :=
  run_from_eq row23068Orientation.signs 32 22 0xa14343a2a342a142a132423143214390a3b8a2734273745354b1ba71b4714371b75140517321432143b0a3b8b7a842977194a18487537532713284b174b154b1ba71b75192314231b4904390b460843032107194b7538053753271327451b351b05180514051325021505310 box23068_4_gram37_run0_eq (box23068_4_gram37_run32_eq)

def box23068_4_gram37 : Tree 12 := .close 54 0xa14343a2a342a142a132423143214390a3b8a2734273745354b1ba71b4714371b75140517321432143b0a3b8b7a842977194a18487537532713284b174b154b1ba71b75192314231b4904390b460843032107194b7538053753271327451b351b05180514051325021505310
private theorem box23068_4_gram37_checked : box23068_4_gram37.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram36_left = true :=
  Tree.checkToFrom_close_eq box23068_4_gram37_run (by decide +kernel)

private def box23068_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram36_right.bind (run row23068Orientation.signs 29 0xa273a243327173214321a3b87194427374532153753254b1ba714371b751435143b0b49032104297b7537132b351b05192314231325021505310))).map Grid.toRows)
private def box23068_4_gram38_run0 : Option (Grid 12) := box23068_4_gram38_run0Rows.map Grid.ofRows
private theorem box23068_4_gram38_run0_eq : (box23068_4_gram36_right.bind (run row23068Orientation.signs 29 0xa273a243327173214321a3b87194427374532153753254b1ba714371b751435143b0b49032104297b7537132b351b05192314231325021505310)) = box23068_4_gram38_run0 := by decide +kernel

private theorem box23068_4_gram38_run : box23068_4_gram36_right.bind (run row23068Orientation.signs 29 0xa273a243327173214321a3b87194427374532153753254b1ba714371b751435143b0b49032104297b7537132b351b05192314231325021505310) = box23068_4_gram38_run0 :=
  box23068_4_gram38_run0_eq

def box23068_4_gram38 : Tree 12 := .close 29 0xa273a243327173214321a3b87194427374532153753254b1ba714371b751435143b0b49032104297b7537132b351b05192314231325021505310
private theorem box23068_4_gram38_checked : box23068_4_gram38.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box23068_4_gram38_run (by decide +kernel)

def box23068_4_gram36 : Tree 12 := .split 21 0x7194745171947451719474607632a184635284b154b1b78165b091b0b490b960b4608430875385b1b051 0 5 (194861690997311) box23068_4_gram37 box23068_4_gram38
private theorem box23068_4_gram36_checked : box23068_4_gram36.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram35_left = true :=
  Tree.checkToFrom_split_eq box23068_4_gram36_run box23068_4_gram36_left_eq box23068_4_gram36_right_eq box23068_4_gram37_checked box23068_4_gram38_checked

private def box23068_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram35_right.bind (run row23068Orientation.signs 32 0xa3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a374b1ba71b751a3b8b7a884a77194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b751a3b8b7a8719474b1ba71b751b7a8719474b1ba71b751719474b1b7517194a184b732b78191b0b960b460b7a8875385b1ba81b351b251b051))).map Grid.toRows)
private def box23068_4_gram39_run0 : Option (Grid 12) := box23068_4_gram39_run0Rows.map Grid.ofRows
private theorem box23068_4_gram39_run0_eq : (box23068_4_gram35_right.bind (run row23068Orientation.signs 32 0xa3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a374b1ba71b751a3b8b7a884a77194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b751a3b8b7a8719474b1ba71b751b7a8719474b1ba71b751719474b1b7517194a184b732b78191b0b960b460b7a8875385b1ba81b351b251b051)) = box23068_4_gram39_run0 := by decide +kernel

private def box23068_4_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram39_run0.bind (run row23068Orientation.signs 32 0xa3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a374b1ba71b751a3b8b7a884a77194a18487a374b1ba71b751a3b8b7a884a77194))).map Grid.toRows)
private def box23068_4_gram39_run32 : Option (Grid 12) := box23068_4_gram39_run32Rows.map Grid.ofRows
private theorem box23068_4_gram39_run32_eq : (box23068_4_gram39_run0.bind (run row23068Orientation.signs 32 0xa3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a374b1ba71b751a3b8b7a884a77194a18487a374b1ba71b751a3b8b7a884a77194)) = box23068_4_gram39_run32 := by decide +kernel

private def box23068_4_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram39_run32.bind (run row23068Orientation.signs 13 0xa3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a3))).map Grid.toRows)
private def box23068_4_gram39_run64 : Option (Grid 12) := box23068_4_gram39_run64Rows.map Grid.ofRows
private theorem box23068_4_gram39_run64_eq : (box23068_4_gram39_run32.bind (run row23068Orientation.signs 13 0xa3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a3)) = box23068_4_gram39_run64 := by decide +kernel

private theorem box23068_4_gram39_run : box23068_4_gram35_right.bind (run row23068Orientation.signs 77 0xa3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a374b1ba71b751a3b8b7a884a77194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b751a3b8b7a8719474b1ba71b751b7a8719474b1ba71b751719474b1b7517194a184b732b78191b0b960b460b7a8875385b1ba81b351b251b051) = box23068_4_gram39_run64 :=
  run_from_eq row23068Orientation.signs 32 45 0xa3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a374b1ba71b751a3b8b7a884a77194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b751a3b8b7a8719474b1ba71b751b7a8719474b1ba71b751719474b1b7517194a184b732b78191b0b960b460b7a8875385b1ba81b351b251b051 box23068_4_gram39_run0_eq (run_from_eq row23068Orientation.signs 32 13 0xa3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a374b1ba71b751a3b8b7a884a77194a18487a374b1ba71b751a3b8b7a884a77194 box23068_4_gram39_run32_eq (box23068_4_gram39_run64_eq))

private def box23068_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram39_run64 0 0 0 5 (194861690997311) false).map Grid.toRows)
private def box23068_4_gram39_left : Option (Grid 12) := box23068_4_gram39_leftRows.map Grid.ofRows
private theorem box23068_4_gram39_left_eq : splitChild? row23068Orientation.signs box23068_4_gram39_run64 0 0 0 5 (194861690997311) false = box23068_4_gram39_left := by decide +kernel

private def box23068_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram39_run64 0 0 0 5 (194861690997311) true).map Grid.toRows)
private def box23068_4_gram39_right : Option (Grid 12) := box23068_4_gram39_rightRows.map Grid.ofRows
private theorem box23068_4_gram39_right_eq : splitChild? row23068Orientation.signs box23068_4_gram39_run64 0 0 0 5 (194861690997311) true = box23068_4_gram39_right := by decide +kernel

private def box23068_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram39_left.bind (run row23068Orientation.signs 18 0x71a4a174713274b1b7513210b7a8a1b5ba73a573875375327132b3517321325021505310))).map Grid.toRows)
private def box23068_4_gram40_run0 : Option (Grid 12) := box23068_4_gram40_run0Rows.map Grid.ofRows
private theorem box23068_4_gram40_run0_eq : (box23068_4_gram39_left.bind (run row23068Orientation.signs 18 0x71a4a174713274b1b7513210b7a8a1b5ba73a573875375327132b3517321325021505310)) = box23068_4_gram40_run0 := by decide +kernel

private theorem box23068_4_gram40_run : box23068_4_gram39_left.bind (run row23068Orientation.signs 18 0x71a4a174713274b1b7513210b7a8a1b5ba73a573875375327132b3517321325021505310) = box23068_4_gram40_run0 :=
  box23068_4_gram40_run0_eq

def box23068_4_gram40 : Tree 12 := .close 18 0x71a4a174713274b1b7513210b7a8a1b5ba73a573875375327132b3517321325021505310
private theorem box23068_4_gram40_checked : box23068_4_gram40.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram39_left = true :=
  Tree.checkToFrom_close_eq box23068_4_gram40_run (by decide +kernel)

private def box23068_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram39_right.bind (run row23068Orientation.signs 32 0xa432a2b142a1ba714371b271a2713271b751b251743173214321a3b8b7a84297a1b571a4a18487a3ba73a573a2739273a173217387537153753274b13271b751b351923142317321325021505310))).map Grid.toRows)
private def box23068_4_gram41_run0 : Option (Grid 12) := box23068_4_gram41_run0Rows.map Grid.ofRows
private theorem box23068_4_gram41_run0_eq : (box23068_4_gram39_right.bind (run row23068Orientation.signs 32 0xa432a2b142a1ba714371b271a2713271b751b251743173214321a3b8b7a84297a1b571a4a18487a3ba73a573a2739273a173217387537153753274b13271b751b351923142317321325021505310)) = box23068_4_gram41_run0 := by decide +kernel

private def box23068_4_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram41_run0.bind (run row23068Orientation.signs 7 0xa432a2b142a1ba714371b271a271))).map Grid.toRows)
private def box23068_4_gram41_run32 : Option (Grid 12) := box23068_4_gram41_run32Rows.map Grid.ofRows
private theorem box23068_4_gram41_run32_eq : (box23068_4_gram41_run0.bind (run row23068Orientation.signs 7 0xa432a2b142a1ba714371b271a271)) = box23068_4_gram41_run32 := by decide +kernel

private theorem box23068_4_gram41_run : box23068_4_gram39_right.bind (run row23068Orientation.signs 39 0xa432a2b142a1ba714371b271a2713271b751b251743173214321a3b8b7a84297a1b571a4a18487a3ba73a573a2739273a173217387537153753274b13271b751b351923142317321325021505310) = box23068_4_gram41_run32 :=
  run_from_eq row23068Orientation.signs 32 7 0xa432a2b142a1ba714371b271a2713271b751b251743173214321a3b8b7a84297a1b571a4a18487a3ba73a573a2739273a173217387537153753274b13271b751b351923142317321325021505310 box23068_4_gram41_run0_eq (box23068_4_gram41_run32_eq)

def box23068_4_gram41 : Tree 12 := .close 39 0xa432a2b142a1ba714371b271a2713271b751b251743173214321a3b8b7a84297a1b571a4a18487a3ba73a573a2739273a173217387537153753274b13271b751b351923142317321325021505310
private theorem box23068_4_gram41_checked : box23068_4_gram41.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram39_right = true :=
  Tree.checkToFrom_close_eq box23068_4_gram41_run (by decide +kernel)

def box23068_4_gram39 : Tree 12 := .split 77 0xa3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b751a3b8b7a87194a18487a374b1ba71b751a3b8b7a884a77194a18487a374b1ba71b751a3b8b7a884a7719487a374b1ba71b751a3b8b7a8719474b1ba71b751b7a8719474b1ba71b751719474b1b7517194a184b732b78191b0b960b460b7a8875385b1ba81b351b251b051 0 5 (194861690997311) box23068_4_gram40 box23068_4_gram41
private theorem box23068_4_gram39_checked : box23068_4_gram39.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram35_right = true :=
  Tree.checkToFrom_split_eq box23068_4_gram39_run box23068_4_gram39_left_eq box23068_4_gram39_right_eq box23068_4_gram40_checked box23068_4_gram41_checked

def box23068_4_gram35 : Tree 12 := .split 9 0x753271323210215342103210215321505310 1 11 (95083181855907) box23068_4_gram36 box23068_4_gram39
private theorem box23068_4_gram35_checked : box23068_4_gram35.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram31_right = true :=
  Tree.checkToFrom_split_eq box23068_4_gram35_run box23068_4_gram35_left_eq box23068_4_gram35_right_eq box23068_4_gram36_checked box23068_4_gram39_checked

def box23068_4_gram31 : Tree 12 := .split 0 0x0 0 5 (184088319321446) box23068_4_gram32 box23068_4_gram35
private theorem box23068_4_gram31_checked : box23068_4_gram31.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box23068_4_gram31_run box23068_4_gram31_left_eq box23068_4_gram31_right_eq box23068_4_gram32_checked box23068_4_gram35_checked

private def box23068_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram30_right.bind (run row23068Orientation.signs 16 0xb732b78161b5b1858753b25385b1b38161b0b18585b1b251b05181b5b185ba81))).map Grid.toRows)
private def box23068_4_gram42_run0 : Option (Grid 12) := box23068_4_gram42_run0Rows.map Grid.ofRows
private theorem box23068_4_gram42_run0_eq : (box23068_4_gram30_right.bind (run row23068Orientation.signs 16 0xb732b78161b5b1858753b25385b1b38161b0b18585b1b251b05181b5b185ba81)) = box23068_4_gram42_run0 := by decide +kernel

private theorem box23068_4_gram42_run : box23068_4_gram30_right.bind (run row23068Orientation.signs 16 0xb732b78161b5b1858753b25385b1b38161b0b18585b1b251b05181b5b185ba81) = box23068_4_gram42_run0 :=
  box23068_4_gram42_run0_eq

private def box23068_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram42_run0 0 0 0 5 (184088319321446) false).map Grid.toRows)
private def box23068_4_gram42_left : Option (Grid 12) := box23068_4_gram42_leftRows.map Grid.ofRows
private theorem box23068_4_gram42_left_eq : splitChild? row23068Orientation.signs box23068_4_gram42_run0 0 0 0 5 (184088319321446) false = box23068_4_gram42_left := by decide +kernel

private def box23068_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram42_run0 0 0 0 5 (184088319321446) true).map Grid.toRows)
private def box23068_4_gram42_right : Option (Grid 12) := box23068_4_gram42_rightRows.map Grid.ofRows
private theorem box23068_4_gram42_right_eq : splitChild? row23068Orientation.signs box23068_4_gram42_run0 0 0 0 5 (184088319321446) true = box23068_4_gram42_right := by decide +kernel

private def box23068_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram42_left.bind (run row23068Orientation.signs 3 0x81b585315310))).map Grid.toRows)
private def box23068_4_gram43_run0 : Option (Grid 12) := box23068_4_gram43_run0Rows.map Grid.ofRows
private theorem box23068_4_gram43_run0_eq : (box23068_4_gram42_left.bind (run row23068Orientation.signs 3 0x81b585315310)) = box23068_4_gram43_run0 := by decide +kernel

private theorem box23068_4_gram43_run : box23068_4_gram42_left.bind (run row23068Orientation.signs 3 0x81b585315310) = box23068_4_gram43_run0 :=
  box23068_4_gram43_run0_eq

def box23068_4_gram43 : Tree 12 := .close 3 0x81b585315310
private theorem box23068_4_gram43_checked : box23068_4_gram43.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram42_left = true :=
  Tree.checkToFrom_close_eq box23068_4_gram43_run (by decide +kernel)

private def box23068_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram42_right.bind (run row23068Orientation.signs 32 0xb7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719487537532713274b1ba71b7513210719421537532713274b1b75132107194a1842153753274b1b75184513210b7a87194875321537532713254b1b460746091603210406161b0b96061b52153b051215065105310))).map Grid.toRows)
private def box23068_4_gram44_run0 : Option (Grid 12) := box23068_4_gram44_run0Rows.map Grid.ofRows
private theorem box23068_4_gram44_run0_eq : (box23068_4_gram42_right.bind (run row23068Orientation.signs 32 0xb7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719487537532713274b1ba71b7513210719421537532713274b1b75132107194a1842153753274b1b75184513210b7a87194875321537532713254b1b460746091603210406161b0b96061b52153b051215065105310)) = box23068_4_gram44_run0 := by decide +kernel

private def box23068_4_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram44_run0.bind (run row23068Orientation.signs 27 0xb7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719487537532713274b1ba71b7513210719421537532))).map Grid.toRows)
private def box23068_4_gram44_run32 : Option (Grid 12) := box23068_4_gram44_run32Rows.map Grid.ofRows
private theorem box23068_4_gram44_run32_eq : (box23068_4_gram44_run0.bind (run row23068Orientation.signs 27 0xb7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719487537532713274b1ba71b7513210719421537532)) = box23068_4_gram44_run32 := by decide +kernel

private theorem box23068_4_gram44_run : box23068_4_gram42_right.bind (run row23068Orientation.signs 59 0xb7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719487537532713274b1ba71b7513210719421537532713274b1b75132107194a1842153753274b1b75184513210b7a87194875321537532713254b1b460746091603210406161b0b96061b52153b051215065105310) = box23068_4_gram44_run32 :=
  run_from_eq row23068Orientation.signs 32 27 0xb7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719487537532713274b1ba71b7513210719421537532713274b1b75132107194a1842153753274b1b75184513210b7a87194875321537532713254b1b460746091603210406161b0b96061b52153b051215065105310 box23068_4_gram44_run0_eq (box23068_4_gram44_run32_eq)

private def box23068_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram44_run32 0 0 1 11 (121630446393941) false).map Grid.toRows)
private def box23068_4_gram44_left : Option (Grid 12) := box23068_4_gram44_leftRows.map Grid.ofRows
private theorem box23068_4_gram44_left_eq : splitChild? row23068Orientation.signs box23068_4_gram44_run32 0 0 1 11 (121630446393941) false = box23068_4_gram44_left := by decide +kernel

private def box23068_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram44_run32 0 0 1 11 (121630446393941) true).map Grid.toRows)
private def box23068_4_gram44_right : Option (Grid 12) := box23068_4_gram44_rightRows.map Grid.ofRows
private theorem box23068_4_gram44_right_eq : splitChild? row23068Orientation.signs box23068_4_gram44_run32 0 0 1 11 (121630446393941) true = box23068_4_gram44_right := by decide +kernel

private def box23068_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram44_left.bind (run row23068Orientation.signs 32 0x85a4a57384b154b1a581b471b751b460b7a871b5a3857194a184a573a53284b174b1a581ba714061b751875191b061b0b490b960b460a3b8b7a884a761b57194a184875385b184b174b1ba71b751b351b05191b0))).map Grid.toRows)
private def box23068_4_gram45_run0 : Option (Grid 12) := box23068_4_gram45_run0Rows.map Grid.ofRows
private theorem box23068_4_gram45_run0_eq : (box23068_4_gram44_left.bind (run row23068Orientation.signs 32 0x85a4a57384b154b1a581b471b751b460b7a871b5a3857194a184a573a53284b174b1a581ba714061b751875191b061b0b490b960b460a3b8b7a884a761b57194a184875385b184b174b1ba71b751b351b05191b0)) = box23068_4_gram45_run0 := by decide +kernel

private def box23068_4_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram45_run0.bind (run row23068Orientation.signs 10 0x85a4a57384b154b1a581b471b751b460b7a871b5))).map Grid.toRows)
private def box23068_4_gram45_run32 : Option (Grid 12) := box23068_4_gram45_run32Rows.map Grid.ofRows
private theorem box23068_4_gram45_run32_eq : (box23068_4_gram45_run0.bind (run row23068Orientation.signs 10 0x85a4a57384b154b1a581b471b751b460b7a871b5)) = box23068_4_gram45_run32 := by decide +kernel

private theorem box23068_4_gram45_run : box23068_4_gram44_left.bind (run row23068Orientation.signs 42 0x85a4a57384b154b1a581b471b751b460b7a871b5a3857194a184a573a53284b174b1a581ba714061b751875191b061b0b490b960b460a3b8b7a884a761b57194a184875385b184b174b1ba71b751b351b05191b0) = box23068_4_gram45_run32 :=
  run_from_eq row23068Orientation.signs 32 10 0x85a4a57384b154b1a581b471b751b460b7a871b5a3857194a184a573a53284b174b1a581ba714061b751875191b061b0b490b960b460a3b8b7a884a761b57194a184875385b184b174b1ba71b751b351b05191b0 box23068_4_gram45_run0_eq (box23068_4_gram45_run32_eq)

def box23068_4_gram45 : Tree 12 := .close 42 0x85a4a57384b154b1a581b471b751b460b7a871b5a3857194a184a573a53284b174b1a581ba714061b751875191b061b0b490b960b460a3b8b7a884a761b57194a184875385b184b174b1ba71b751b351b05191b0
private theorem box23068_4_gram45_checked : box23068_4_gram45.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram44_left = true :=
  Tree.checkToFrom_close_eq box23068_4_gram45_run (by decide +kernel)

private def box23068_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram44_right.bind (run row23068Orientation.signs 4 0xb851853181b585b1))).map Grid.toRows)
private def box23068_4_gram46_run0 : Option (Grid 12) := box23068_4_gram46_run0Rows.map Grid.ofRows
private theorem box23068_4_gram46_run0_eq : (box23068_4_gram44_right.bind (run row23068Orientation.signs 4 0xb851853181b585b1)) = box23068_4_gram46_run0 := by decide +kernel

private theorem box23068_4_gram46_run : box23068_4_gram44_right.bind (run row23068Orientation.signs 4 0xb851853181b585b1) = box23068_4_gram46_run0 :=
  box23068_4_gram46_run0_eq

def box23068_4_gram46 : Tree 12 := .close 4 0xb851853181b585b1
private theorem box23068_4_gram46_checked : box23068_4_gram46.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram44_right = true :=
  Tree.checkToFrom_close_eq box23068_4_gram46_run (by decide +kernel)

def box23068_4_gram44 : Tree 12 := .split 59 0xb7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719487537532713274b1ba71b7513210719421537532713274b1b75132107194a1842153753274b1b75184513210b7a87194875321537532713254b1b460746091603210406161b0b96061b52153b051215065105310 1 11 (121630446393941) box23068_4_gram45 box23068_4_gram46
private theorem box23068_4_gram44_checked : box23068_4_gram44.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram42_right = true :=
  Tree.checkToFrom_split_eq box23068_4_gram44_run box23068_4_gram44_left_eq box23068_4_gram44_right_eq box23068_4_gram45_checked box23068_4_gram46_checked

def box23068_4_gram42 : Tree 12 := .split 16 0xb732b78161b5b1858753b25385b1b38161b0b18585b1b251b05181b5b185ba81 0 5 (184088319321446) box23068_4_gram43 box23068_4_gram44
private theorem box23068_4_gram42_checked : box23068_4_gram42.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram30_right = true :=
  Tree.checkToFrom_split_eq box23068_4_gram42_run box23068_4_gram42_left_eq box23068_4_gram42_right_eq box23068_4_gram43_checked box23068_4_gram44_checked

def box23068_4_gram30 : Tree 12 := .split 9 0x917371322130321021532130321021535310 1 11 (110007172307814) box23068_4_gram31 box23068_4_gram42
private theorem box23068_4_gram30_checked : box23068_4_gram30.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box23068_4_gram30_run box23068_4_gram30_left_eq box23068_4_gram30_right_eq box23068_4_gram31_checked box23068_4_gram42_checked

def box23068_4_gram28 : Tree 12 := .split 4 0x21303210ba815021 0 5 (162541575969715) box23068_4_gram29 box23068_4_gram30
theorem box23068_4_gram28_checked : box23068_4_gram28.checkToFrom row23068Orientation.signs (fun _ => false) box23068_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box23068_4_gram28_run box23068_4_gram28_left_eq box23068_4_gram28_right_eq box23068_4_gram29_checked box23068_4_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
