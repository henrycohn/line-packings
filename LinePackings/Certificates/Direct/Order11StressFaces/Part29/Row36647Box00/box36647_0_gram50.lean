module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

/-! # Gram checks for row 36647 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram49_left.bind (run row36647Orientation.signs 2 0x91544251))).map Grid.toRows)
private def box36647_0_gram50_run0 : Option (Grid 11) := box36647_0_gram50_run0Rows.map Grid.ofRows
private theorem box36647_0_gram50_run0_eq : (box36647_0_gram49_left.bind (run row36647Orientation.signs 2 0x91544251)) = box36647_0_gram50_run0 := by decide +kernel

private theorem box36647_0_gram50_run : box36647_0_gram49_left.bind (run row36647Orientation.signs 2 0x91544251) = box36647_0_gram50_run0 :=
  box36647_0_gram50_run0_eq

private def box36647_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram50_run0 0 0 4 6 (-142622073275568) false).map Grid.toRows)
private def box36647_0_gram50_left : Option (Grid 11) := box36647_0_gram50_leftRows.map Grid.ofRows
private theorem box36647_0_gram50_left_eq : splitChild? row36647Orientation.signs box36647_0_gram50_run0 0 0 4 6 (-142622073275568) false = box36647_0_gram50_left := by decide +kernel

private def box36647_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram50_run0 0 0 4 6 (-142622073275568) true).map Grid.toRows)
private def box36647_0_gram50_right : Option (Grid 11) := box36647_0_gram50_rightRows.map Grid.ofRows
private theorem box36647_0_gram50_right_eq : splitChild? row36647Orientation.signs box36647_0_gram50_run0 0 0 4 6 (-142622073275568) true = box36647_0_gram50_right := by decide +kernel

private def box36647_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram50_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
private def box36647_0_gram51_run0 : Option (Grid 11) := box36647_0_gram51_run0Rows.map Grid.ofRows
private theorem box36647_0_gram51_run0_eq : (box36647_0_gram50_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_0_gram51_run0 := by decide +kernel

private theorem box36647_0_gram51_run : box36647_0_gram50_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_0_gram51_run0 :=
  box36647_0_gram51_run0_eq

private def box36647_0_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram51_run0 0 0 5 6 (116609310415177) false).map Grid.toRows)
private def box36647_0_gram51_left : Option (Grid 11) := box36647_0_gram51_leftRows.map Grid.ofRows
private theorem box36647_0_gram51_left_eq : splitChild? row36647Orientation.signs box36647_0_gram51_run0 0 0 5 6 (116609310415177) false = box36647_0_gram51_left := by decide +kernel

private def box36647_0_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram51_run0 0 0 5 6 (116609310415177) true).map Grid.toRows)
private def box36647_0_gram51_right : Option (Grid 11) := box36647_0_gram51_rightRows.map Grid.ofRows
private theorem box36647_0_gram51_right_eq : splitChild? row36647Orientation.signs box36647_0_gram51_run0 0 0 5 6 (116609310415177) true = box36647_0_gram51_right := by decide +kernel

private def box36647_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram51_left.bind (run row36647Orientation.signs 8 0x61522165615221a66194915442a6a2659564))).map Grid.toRows)
private def box36647_0_gram52_run0 : Option (Grid 11) := box36647_0_gram52_run0Rows.map Grid.ofRows
private theorem box36647_0_gram52_run0_eq : (box36647_0_gram51_left.bind (run row36647Orientation.signs 8 0x61522165615221a66194915442a6a2659564)) = box36647_0_gram52_run0 := by decide +kernel

private def box36647_0_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram52_run0.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_0_gram52_run8 : Option (Grid 11) := box36647_0_gram52_run8Rows.map Grid.ofRows
private theorem box36647_0_gram52_run8_eq : (box36647_0_gram52_run0.bind (run row36647Orientation.signs 1 0x6152)) = box36647_0_gram52_run8 := by decide +kernel

private theorem box36647_0_gram52_run : box36647_0_gram51_left.bind (run row36647Orientation.signs 9 0x61522165615221a66194915442a6a2659564) = box36647_0_gram52_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x61522165615221a66194915442a6a2659564 box36647_0_gram52_run0_eq (box36647_0_gram52_run8_eq)

private def box36647_0_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram52_run8 0 0 4 5 (12558258973617) false).map Grid.toRows)
private def box36647_0_gram52_left : Option (Grid 11) := box36647_0_gram52_leftRows.map Grid.ofRows
private theorem box36647_0_gram52_left_eq : splitChild? row36647Orientation.signs box36647_0_gram52_run8 0 0 4 5 (12558258973617) false = box36647_0_gram52_left := by decide +kernel

private def box36647_0_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram52_run8 0 0 4 5 (12558258973617) true).map Grid.toRows)
private def box36647_0_gram52_right : Option (Grid 11) := box36647_0_gram52_rightRows.map Grid.ofRows
private theorem box36647_0_gram52_right_eq : splitChild? row36647Orientation.signs box36647_0_gram52_run8 0 0 4 5 (12558258973617) true = box36647_0_gram52_right := by decide +kernel

private def box36647_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram52_left.bind (run row36647Orientation.signs 8 0x405150213120216561949154a4659564a4517451))).map Grid.toRows)
private def box36647_0_gram53_run0 : Option (Grid 11) := box36647_0_gram53_run0Rows.map Grid.ofRows
private theorem box36647_0_gram53_run0_eq : (box36647_0_gram52_left.bind (run row36647Orientation.signs 8 0x405150213120216561949154a4659564a4517451)) = box36647_0_gram53_run0 := by decide +kernel

private def box36647_0_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram53_run0.bind (run row36647Orientation.signs 2 0x40515021))).map Grid.toRows)
private def box36647_0_gram53_run8 : Option (Grid 11) := box36647_0_gram53_run8Rows.map Grid.ofRows
private theorem box36647_0_gram53_run8_eq : (box36647_0_gram53_run0.bind (run row36647Orientation.signs 2 0x40515021)) = box36647_0_gram53_run8 := by decide +kernel

private theorem box36647_0_gram53_run : box36647_0_gram52_left.bind (run row36647Orientation.signs 10 0x405150213120216561949154a4659564a4517451) = box36647_0_gram53_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x405150213120216561949154a4659564a4517451 box36647_0_gram53_run0_eq (box36647_0_gram53_run8_eq)

private def box36647_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram53_run8 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram53_left : Option (Grid 11) := box36647_0_gram53_leftRows.map Grid.ofRows
private theorem box36647_0_gram53_left_eq : splitChild? row36647Orientation.signs box36647_0_gram53_run8 0 0 4 6 (-168634836135958) false = box36647_0_gram53_left := by decide +kernel

private def box36647_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram53_run8 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram53_right : Option (Grid 11) := box36647_0_gram53_rightRows.map Grid.ofRows
private theorem box36647_0_gram53_right_eq : splitChild? row36647Orientation.signs box36647_0_gram53_run8 0 0 4 6 (-168634836135958) true = box36647_0_gram53_right := by decide +kernel

private def box36647_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram53_left.bind (run row36647Orientation.signs 8 0x9075908450848054705470838792749250424081904180418120821085a692a682a69586a984986485648654805440518041502185a642a681a6a465216586a4869485948194619498649164))).map Grid.toRows)
private def box36647_0_gram54_run0 : Option (Grid 11) := box36647_0_gram54_run0Rows.map Grid.ofRows
private theorem box36647_0_gram54_run0_eq : (box36647_0_gram53_left.bind (run row36647Orientation.signs 8 0x9075908450848054705470838792749250424081904180418120821085a692a682a69586a984986485648654805440518041502185a642a681a6a465216586a4869485948194619498649164)) = box36647_0_gram54_run0 := by decide +kernel

private def box36647_0_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram54_run0.bind (run row36647Orientation.signs 8 0x9075908450848054705470838792749250424081904180418120821085a692a682a69586a984986485648654805440518041502185a642a681a6a465))).map Grid.toRows)
private def box36647_0_gram54_run8 : Option (Grid 11) := box36647_0_gram54_run8Rows.map Grid.ofRows
private theorem box36647_0_gram54_run8_eq : (box36647_0_gram54_run0.bind (run row36647Orientation.signs 8 0x9075908450848054705470838792749250424081904180418120821085a692a682a69586a984986485648654805440518041502185a642a681a6a465)) = box36647_0_gram54_run8 := by decide +kernel

private def box36647_0_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram54_run8.bind (run row36647Orientation.signs 8 0x9075908450848054705470838792749250424081904180418120821085a692a682a69586a984986485648654))).map Grid.toRows)
private def box36647_0_gram54_run16 : Option (Grid 11) := box36647_0_gram54_run16Rows.map Grid.ofRows
private theorem box36647_0_gram54_run16_eq : (box36647_0_gram54_run8.bind (run row36647Orientation.signs 8 0x9075908450848054705470838792749250424081904180418120821085a692a682a69586a984986485648654)) = box36647_0_gram54_run16 := by decide +kernel

private def box36647_0_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram54_run16.bind (run row36647Orientation.signs 8 0x90759084508480547054708387927492504240819041804181208210))).map Grid.toRows)
private def box36647_0_gram54_run24 : Option (Grid 11) := box36647_0_gram54_run24Rows.map Grid.ofRows
private theorem box36647_0_gram54_run24_eq : (box36647_0_gram54_run16.bind (run row36647Orientation.signs 8 0x90759084508480547054708387927492504240819041804181208210)) = box36647_0_gram54_run24 := by decide +kernel

private def box36647_0_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram54_run24.bind (run row36647Orientation.signs 6 0x907590845084805470547083))).map Grid.toRows)
private def box36647_0_gram54_run32 : Option (Grid 11) := box36647_0_gram54_run32Rows.map Grid.ofRows
private theorem box36647_0_gram54_run32_eq : (box36647_0_gram54_run24.bind (run row36647Orientation.signs 6 0x907590845084805470547083)) = box36647_0_gram54_run32 := by decide +kernel

private theorem box36647_0_gram54_run : box36647_0_gram53_left.bind (run row36647Orientation.signs 38 0x9075908450848054705470838792749250424081904180418120821085a692a682a69586a984986485648654805440518041502185a642a681a6a465216586a4869485948194619498649164) = box36647_0_gram54_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x9075908450848054705470838792749250424081904180418120821085a692a682a69586a984986485648654805440518041502185a642a681a6a465216586a4869485948194619498649164 box36647_0_gram54_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x9075908450848054705470838792749250424081904180418120821085a692a682a69586a984986485648654805440518041502185a642a681a6a465 box36647_0_gram54_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x9075908450848054705470838792749250424081904180418120821085a692a682a69586a984986485648654 box36647_0_gram54_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x90759084508480547054708387927492504240819041804181208210 box36647_0_gram54_run24_eq (box36647_0_gram54_run32_eq))))

def box36647_0_gram54 : Tree 11 := .close 38 0x9075908450848054705470838792749250424081904180418120821085a692a682a69586a984986485648654805440518041502185a642a681a6a465216586a4869485948194619498649164
private theorem box36647_0_gram54_checked : box36647_0_gram54.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram53_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram54_run (by decide +kernel)

private def box36647_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram53_right.bind (run row36647Orientation.signs 8 0x20979286708382738792809286a190418210321092a682a681a680658194a9849864605286a15061405150213120321085a6a465a165216586a481946194986485649164))).map Grid.toRows)
private def box36647_0_gram55_run0 : Option (Grid 11) := box36647_0_gram55_run0Rows.map Grid.ofRows
private theorem box36647_0_gram55_run0_eq : (box36647_0_gram53_right.bind (run row36647Orientation.signs 8 0x20979286708382738792809286a190418210321092a682a681a680658194a9849864605286a15061405150213120321085a6a465a165216586a481946194986485649164)) = box36647_0_gram55_run0 := by decide +kernel

private def box36647_0_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram55_run0.bind (run row36647Orientation.signs 8 0x20979286708382738792809286a190418210321092a682a681a680658194a9849864605286a15061405150213120321085a6a465))).map Grid.toRows)
private def box36647_0_gram55_run8 : Option (Grid 11) := box36647_0_gram55_run8Rows.map Grid.ofRows
private theorem box36647_0_gram55_run8_eq : (box36647_0_gram55_run0.bind (run row36647Orientation.signs 8 0x20979286708382738792809286a190418210321092a682a681a680658194a9849864605286a15061405150213120321085a6a465)) = box36647_0_gram55_run8 := by decide +kernel

private def box36647_0_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram55_run8.bind (run row36647Orientation.signs 8 0x20979286708382738792809286a190418210321092a682a681a680658194a98498646052))).map Grid.toRows)
private def box36647_0_gram55_run16 : Option (Grid 11) := box36647_0_gram55_run16Rows.map Grid.ofRows
private theorem box36647_0_gram55_run16_eq : (box36647_0_gram55_run8.bind (run row36647Orientation.signs 8 0x20979286708382738792809286a190418210321092a682a681a680658194a98498646052)) = box36647_0_gram55_run16 := by decide +kernel

private def box36647_0_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram55_run16.bind (run row36647Orientation.signs 8 0x20979286708382738792809286a1904182103210))).map Grid.toRows)
private def box36647_0_gram55_run24 : Option (Grid 11) := box36647_0_gram55_run24Rows.map Grid.ofRows
private theorem box36647_0_gram55_run24_eq : (box36647_0_gram55_run16.bind (run row36647Orientation.signs 8 0x20979286708382738792809286a1904182103210)) = box36647_0_gram55_run24 := by decide +kernel

private def box36647_0_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram55_run24.bind (run row36647Orientation.signs 2 0x20979286))).map Grid.toRows)
private def box36647_0_gram55_run32 : Option (Grid 11) := box36647_0_gram55_run32Rows.map Grid.ofRows
private theorem box36647_0_gram55_run32_eq : (box36647_0_gram55_run24.bind (run row36647Orientation.signs 2 0x20979286)) = box36647_0_gram55_run32 := by decide +kernel

private theorem box36647_0_gram55_run : box36647_0_gram53_right.bind (run row36647Orientation.signs 34 0x20979286708382738792809286a190418210321092a682a681a680658194a9849864605286a15061405150213120321085a6a465a165216586a481946194986485649164) = box36647_0_gram55_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x20979286708382738792809286a190418210321092a682a681a680658194a9849864605286a15061405150213120321085a6a465a165216586a481946194986485649164 box36647_0_gram55_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x20979286708382738792809286a190418210321092a682a681a680658194a9849864605286a15061405150213120321085a6a465 box36647_0_gram55_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x20979286708382738792809286a190418210321092a682a681a680658194a98498646052 box36647_0_gram55_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x20979286708382738792809286a1904182103210 box36647_0_gram55_run24_eq (box36647_0_gram55_run32_eq))))

def box36647_0_gram55 : Tree 11 := .close 34 0x20979286708382738792809286a190418210321092a682a681a680658194a9849864605286a15061405150213120321085a6a465a165216586a481946194986485649164
private theorem box36647_0_gram55_checked : box36647_0_gram55.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram53_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram55_run (by decide +kernel)

def box36647_0_gram53 : Tree 11 := .split 10 0x405150213120216561949154a4659564a4517451 4 6 (-168634836135958) box36647_0_gram54 box36647_0_gram55
private theorem box36647_0_gram53_checked : box36647_0_gram53.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram52_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram53_run box36647_0_gram53_left_eq box36647_0_gram53_right_eq box36647_0_gram54_checked box36647_0_gram55_checked

private def box36647_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram52_right.bind (run row36647Orientation.signs 8 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a681a6a465a16586948654615421546452405150213120321085a642a6a46586946194865491542154645285a642a6a46586a486949564a45264524265312042a6216561949154a45242a69564a4524251))).map Grid.toRows)
private def box36647_0_gram56_run0 : Option (Grid 11) := box36647_0_gram56_run0Rows.map Grid.ofRows
private theorem box36647_0_gram56_run0_eq : (box36647_0_gram52_right.bind (run row36647Orientation.signs 8 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a681a6a465a16586948654615421546452405150213120321085a642a6a46586946194865491542154645285a642a6a46586a486949564a45264524265312042a6216561949154a45242a69564a4524251)) = box36647_0_gram56_run0 := by decide +kernel

private def box36647_0_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram56_run0.bind (run row36647Orientation.signs 8 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a681a6a465a16586948654615421546452405150213120321085a642a6a46586946194865491542154645285a642a6a46586a486949564a45264524265312042a6))).map Grid.toRows)
private def box36647_0_gram56_run8 : Option (Grid 11) := box36647_0_gram56_run8Rows.map Grid.ofRows
private theorem box36647_0_gram56_run8_eq : (box36647_0_gram56_run0.bind (run row36647Orientation.signs 8 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a681a6a465a16586948654615421546452405150213120321085a642a6a46586946194865491542154645285a642a6a46586a486949564a45264524265312042a6)) = box36647_0_gram56_run8 := by decide +kernel

private def box36647_0_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram56_run8.bind (run row36647Orientation.signs 8 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a681a6a465a16586948654615421546452405150213120321085a642a6a46586946194865491542154645285a642a6a465))).map Grid.toRows)
private def box36647_0_gram56_run16 : Option (Grid 11) := box36647_0_gram56_run16Rows.map Grid.ofRows
private theorem box36647_0_gram56_run16_eq : (box36647_0_gram56_run8.bind (run row36647Orientation.signs 8 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a681a6a465a16586948654615421546452405150213120321085a642a6a46586946194865491542154645285a642a6a465)) = box36647_0_gram56_run16 := by decide +kernel

private def box36647_0_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram56_run16.bind (run row36647Orientation.signs 8 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a681a6a465a16586948654615421546452405150213120321085a642a6a4658694))).map Grid.toRows)
private def box36647_0_gram56_run24 : Option (Grid 11) := box36647_0_gram56_run24Rows.map Grid.ofRows
private theorem box36647_0_gram56_run24_eq : (box36647_0_gram56_run16.bind (run row36647Orientation.signs 8 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a681a6a465a16586948654615421546452405150213120321085a642a6a4658694)) = box36647_0_gram56_run24 := by decide +kernel

private def box36647_0_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram56_run24.bind (run row36647Orientation.signs 8 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a681a6a465a16586948654615421546452))).map Grid.toRows)
private def box36647_0_gram56_run32 : Option (Grid 11) := box36647_0_gram56_run32Rows.map Grid.ofRows
private theorem box36647_0_gram56_run32_eq : (box36647_0_gram56_run24.bind (run row36647Orientation.signs 8 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a681a6a465a16586948654615421546452)) = box36647_0_gram56_run32 := by decide +kernel

private def box36647_0_gram56_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram56_run32.bind (run row36647Orientation.signs 8 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a6))).map Grid.toRows)
private def box36647_0_gram56_run40 : Option (Grid 11) := box36647_0_gram56_run40Rows.map Grid.ofRows
private theorem box36647_0_gram56_run40_eq : (box36647_0_gram56_run32.bind (run row36647Orientation.signs 8 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a6)) = box36647_0_gram56_run40 := by decide +kernel

private def box36647_0_gram56_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram56_run40.bind (run row36647Orientation.signs 8 0x8041812082a686548230321085a681a68694865480543120321085a6865464524051))).map Grid.toRows)
private def box36647_0_gram56_run48 : Option (Grid 11) := box36647_0_gram56_run48Rows.map Grid.ofRows
private theorem box36647_0_gram56_run48_eq : (box36647_0_gram56_run40.bind (run row36647Orientation.signs 8 0x8041812082a686548230321085a681a68694865480543120321085a6865464524051)) = box36647_0_gram56_run48 := by decide +kernel

private def box36647_0_gram56_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram56_run48.bind (run row36647Orientation.signs 8 0x8041812082a686548230321085a681a68694))).map Grid.toRows)
private def box36647_0_gram56_run56 : Option (Grid 11) := box36647_0_gram56_run56Rows.map Grid.ofRows
private theorem box36647_0_gram56_run56_eq : (box36647_0_gram56_run48.bind (run row36647Orientation.signs 8 0x8041812082a686548230321085a681a68694)) = box36647_0_gram56_run56 := by decide +kernel

private def box36647_0_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram56_run56.bind (run row36647Orientation.signs 1 0x8041))).map Grid.toRows)
private def box36647_0_gram56_run64 : Option (Grid 11) := box36647_0_gram56_run64Rows.map Grid.ofRows
private theorem box36647_0_gram56_run64_eq : (box36647_0_gram56_run56.bind (run row36647Orientation.signs 1 0x8041)) = box36647_0_gram56_run64 := by decide +kernel

private theorem box36647_0_gram56_run : box36647_0_gram52_right.bind (run row36647Orientation.signs 65 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a681a6a465a16586948654615421546452405150213120321085a642a6a46586946194865491542154645285a642a6a46586a486949564a45264524265312042a6216561949154a45242a69564a4524251) = box36647_0_gram56_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a681a6a465a16586948654615421546452405150213120321085a642a6a46586946194865491542154645285a642a6a46586a486949564a45264524265312042a6216561949154a45242a69564a4524251 box36647_0_gram56_run0_eq (run_from_eq row36647Orientation.signs 8 49 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a681a6a465a16586948654615421546452405150213120321085a642a6a46586946194865491542154645285a642a6a46586a486949564a45264524265312042a6 box36647_0_gram56_run8_eq (run_from_eq row36647Orientation.signs 8 41 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a681a6a465a16586948654615421546452405150213120321085a642a6a46586946194865491542154645285a642a6a465 box36647_0_gram56_run16_eq (run_from_eq row36647Orientation.signs 8 33 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a681a6a465a16586948654615421546452405150213120321085a642a6a4658694 box36647_0_gram56_run24_eq (run_from_eq row36647Orientation.signs 8 25 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a681a6a465a16586948654615421546452 box36647_0_gram56_run32_eq (run_from_eq row36647Orientation.signs 8 17 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a6 box36647_0_gram56_run40_eq (run_from_eq row36647Orientation.signs 8 9 0x8041812082a686548230321085a681a68694865480543120321085a6865464524051 box36647_0_gram56_run48_eq (run_from_eq row36647Orientation.signs 8 1 0x8041812082a686548230321085a681a68694 box36647_0_gram56_run56_eq (box36647_0_gram56_run64_eq))))))))

private def box36647_0_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram56_run64 0 0 4 5 (25564640403812) false).map Grid.toRows)
private def box36647_0_gram56_left : Option (Grid 11) := box36647_0_gram56_leftRows.map Grid.ofRows
private theorem box36647_0_gram56_left_eq : splitChild? row36647Orientation.signs box36647_0_gram56_run64 0 0 4 5 (25564640403812) false = box36647_0_gram56_left := by decide +kernel

private def box36647_0_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram56_run64 0 0 4 5 (25564640403812) true).map Grid.toRows)
private def box36647_0_gram56_right : Option (Grid 11) := box36647_0_gram56_rightRows.map Grid.ofRows
private theorem box36647_0_gram56_right_eq : splitChild? row36647Orientation.signs box36647_0_gram56_run64 0 0 4 5 (25564640403812) true = box36647_0_gram56_right := by decide +kernel

private def box36647_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram56_left.bind (run row36647Orientation.signs 8 0x20812180812082a6869481949864916486549154805464524081425140518120))).map Grid.toRows)
private def box36647_0_gram57_run0 : Option (Grid 11) := box36647_0_gram57_run0Rows.map Grid.ofRows
private theorem box36647_0_gram57_run0_eq : (box36647_0_gram56_left.bind (run row36647Orientation.signs 8 0x20812180812082a6869481949864916486549154805464524081425140518120)) = box36647_0_gram57_run0 := by decide +kernel

private def box36647_0_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram57_run0.bind (run row36647Orientation.signs 8 0x20812180812082a68694819498649164))).map Grid.toRows)
private def box36647_0_gram57_run8 : Option (Grid 11) := box36647_0_gram57_run8Rows.map Grid.ofRows
private theorem box36647_0_gram57_run8_eq : (box36647_0_gram57_run0.bind (run row36647Orientation.signs 8 0x20812180812082a68694819498649164)) = box36647_0_gram57_run8 := by decide +kernel

private theorem box36647_0_gram57_run : box36647_0_gram56_left.bind (run row36647Orientation.signs 16 0x20812180812082a6869481949864916486549154805464524081425140518120) = box36647_0_gram57_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x20812180812082a6869481949864916486549154805464524081425140518120 box36647_0_gram57_run0_eq (box36647_0_gram57_run8_eq)

def box36647_0_gram57 : Tree 11 := .close 16 0x20812180812082a6869481949864916486549154805464524081425140518120
private theorem box36647_0_gram57_checked : box36647_0_gram57.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram56_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram57_run (by decide +kernel)

private def box36647_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram56_right.bind (run row36647Orientation.signs 8 0x619491849864916481545462615265424251))).map Grid.toRows)
private def box36647_0_gram58_run0 : Option (Grid 11) := box36647_0_gram58_run0Rows.map Grid.ofRows
private theorem box36647_0_gram58_run0_eq : (box36647_0_gram56_right.bind (run row36647Orientation.signs 8 0x619491849864916481545462615265424251)) = box36647_0_gram58_run0 := by decide +kernel

private def box36647_0_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram58_run0.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_0_gram58_run8 : Option (Grid 11) := box36647_0_gram58_run8Rows.map Grid.ofRows
private theorem box36647_0_gram58_run8_eq : (box36647_0_gram58_run0.bind (run row36647Orientation.signs 1 0x6194)) = box36647_0_gram58_run8 := by decide +kernel

private theorem box36647_0_gram58_run : box36647_0_gram56_right.bind (run row36647Orientation.signs 9 0x619491849864916481545462615265424251) = box36647_0_gram58_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x619491849864916481545462615265424251 box36647_0_gram58_run0_eq (box36647_0_gram58_run8_eq)

def box36647_0_gram58 : Tree 11 := .close 9 0x619491849864916481545462615265424251
private theorem box36647_0_gram58_checked : box36647_0_gram58.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram56_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram58_run (by decide +kernel)

def box36647_0_gram56 : Tree 11 := .split 65 0x8041812082a686548230321085a681a68694865480543120321085a686546452405185a68654804150213120321085a642a681a6a465a16586948654615421546452405150213120321085a642a6a46586946194865491542154645285a642a6a46586a486949564a45264524265312042a6216561949154a45242a69564a4524251 4 5 (25564640403812) box36647_0_gram57 box36647_0_gram58
private theorem box36647_0_gram56_checked : box36647_0_gram56.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram52_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram56_run box36647_0_gram56_left_eq box36647_0_gram56_right_eq box36647_0_gram57_checked box36647_0_gram58_checked

def box36647_0_gram52 : Tree 11 := .split 9 0x61522165615221a66194915442a6a2659564 4 5 (12558258973617) box36647_0_gram53 box36647_0_gram56
private theorem box36647_0_gram52_checked : box36647_0_gram52.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram51_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram52_run box36647_0_gram52_left_eq box36647_0_gram52_right_eq box36647_0_gram53_checked box36647_0_gram56_checked

private def box36647_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram51_right.bind (run row36647Orientation.signs 3 0xa052a2655062))).map Grid.toRows)
private def box36647_0_gram59_run0 : Option (Grid 11) := box36647_0_gram59_run0Rows.map Grid.ofRows
private theorem box36647_0_gram59_run0_eq : (box36647_0_gram51_right.bind (run row36647Orientation.signs 3 0xa052a2655062)) = box36647_0_gram59_run0 := by decide +kernel

private theorem box36647_0_gram59_run : box36647_0_gram51_right.bind (run row36647Orientation.signs 3 0xa052a2655062) = box36647_0_gram59_run0 :=
  box36647_0_gram59_run0_eq

private def box36647_0_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram59_run0 0 0 4 5 (12558258973617) false).map Grid.toRows)
private def box36647_0_gram59_left : Option (Grid 11) := box36647_0_gram59_leftRows.map Grid.ofRows
private theorem box36647_0_gram59_left_eq : splitChild? row36647Orientation.signs box36647_0_gram59_run0 0 0 4 5 (12558258973617) false = box36647_0_gram59_left := by decide +kernel

private def box36647_0_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram59_run0 0 0 4 5 (12558258973617) true).map Grid.toRows)
private def box36647_0_gram59_right : Option (Grid 11) := box36647_0_gram59_rightRows.map Grid.ofRows
private theorem box36647_0_gram59_right_eq : splitChild? row36647Orientation.signs box36647_0_gram59_run0 0 0 4 5 (12558258973617) true = box36647_0_gram59_right := by decide +kernel

private def box36647_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram59_left.bind (run row36647Orientation.signs 8 0x61523120216586a461949154615242a621a6a465619495649154a4514051))).map Grid.toRows)
private def box36647_0_gram60_run0 : Option (Grid 11) := box36647_0_gram60_run0Rows.map Grid.ofRows
private theorem box36647_0_gram60_run0_eq : (box36647_0_gram59_left.bind (run row36647Orientation.signs 8 0x61523120216586a461949154615242a621a6a465619495649154a4514051)) = box36647_0_gram60_run0 := by decide +kernel

private def box36647_0_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram60_run0.bind (run row36647Orientation.signs 7 0x61523120216586a4619491546152))).map Grid.toRows)
private def box36647_0_gram60_run8 : Option (Grid 11) := box36647_0_gram60_run8Rows.map Grid.ofRows
private theorem box36647_0_gram60_run8_eq : (box36647_0_gram60_run0.bind (run row36647Orientation.signs 7 0x61523120216586a4619491546152)) = box36647_0_gram60_run8 := by decide +kernel

private theorem box36647_0_gram60_run : box36647_0_gram59_left.bind (run row36647Orientation.signs 15 0x61523120216586a461949154615242a621a6a465619495649154a4514051) = box36647_0_gram60_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x61523120216586a461949154615242a621a6a465619495649154a4514051 box36647_0_gram60_run0_eq (box36647_0_gram60_run8_eq)

private def box36647_0_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram60_run8 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram60_left : Option (Grid 11) := box36647_0_gram60_leftRows.map Grid.ofRows
private theorem box36647_0_gram60_left_eq : splitChild? row36647Orientation.signs box36647_0_gram60_run8 0 0 4 6 (-168634836135958) false = box36647_0_gram60_left := by decide +kernel

private def box36647_0_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram60_run8 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram60_right : Option (Grid 11) := box36647_0_gram60_rightRows.map Grid.ofRows
private theorem box36647_0_gram60_right_eq : splitChild? row36647Orientation.signs box36647_0_gram60_run8 0 0 4 6 (-168634836135958) true = box36647_0_gram60_right := by decide +kernel

private def box36647_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram60_left.bind (run row36647Orientation.signs 8 0x4085406550845062608140818120821085a682a681a68065859481949864865485a686546052506185a661948654915485a686a486949564))).map Grid.toRows)
private def box36647_0_gram61_run0 : Option (Grid 11) := box36647_0_gram61_run0Rows.map Grid.ofRows
private theorem box36647_0_gram61_run0_eq : (box36647_0_gram60_left.bind (run row36647Orientation.signs 8 0x4085406550845062608140818120821085a682a681a68065859481949864865485a686546052506185a661948654915485a686a486949564)) = box36647_0_gram61_run0 := by decide +kernel

private def box36647_0_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram61_run0.bind (run row36647Orientation.signs 8 0x4085406550845062608140818120821085a682a681a68065859481949864865485a6865460525061))).map Grid.toRows)
private def box36647_0_gram61_run8 : Option (Grid 11) := box36647_0_gram61_run8Rows.map Grid.ofRows
private theorem box36647_0_gram61_run8_eq : (box36647_0_gram61_run0.bind (run row36647Orientation.signs 8 0x4085406550845062608140818120821085a682a681a68065859481949864865485a6865460525061)) = box36647_0_gram61_run8 := by decide +kernel

private def box36647_0_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram61_run8.bind (run row36647Orientation.signs 8 0x4085406550845062608140818120821085a682a681a68065))).map Grid.toRows)
private def box36647_0_gram61_run16 : Option (Grid 11) := box36647_0_gram61_run16Rows.map Grid.ofRows
private theorem box36647_0_gram61_run16_eq : (box36647_0_gram61_run8.bind (run row36647Orientation.signs 8 0x4085406550845062608140818120821085a682a681a68065)) = box36647_0_gram61_run16 := by decide +kernel

private def box36647_0_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram61_run16.bind (run row36647Orientation.signs 4 0x4085406550845062))).map Grid.toRows)
private def box36647_0_gram61_run24 : Option (Grid 11) := box36647_0_gram61_run24Rows.map Grid.ofRows
private theorem box36647_0_gram61_run24_eq : (box36647_0_gram61_run16.bind (run row36647Orientation.signs 4 0x4085406550845062)) = box36647_0_gram61_run24 := by decide +kernel

private theorem box36647_0_gram61_run : box36647_0_gram60_left.bind (run row36647Orientation.signs 28 0x4085406550845062608140818120821085a682a681a68065859481949864865485a686546052506185a661948654915485a686a486949564) = box36647_0_gram61_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x4085406550845062608140818120821085a682a681a68065859481949864865485a686546052506185a661948654915485a686a486949564 box36647_0_gram61_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x4085406550845062608140818120821085a682a681a68065859481949864865485a6865460525061 box36647_0_gram61_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x4085406550845062608140818120821085a682a681a68065 box36647_0_gram61_run16_eq (box36647_0_gram61_run24_eq)))

def box36647_0_gram61 : Tree 11 := .close 28 0x4085406550845062608140818120821085a682a681a68065859481949864865485a686546052506185a661948654915485a686a486949564
private theorem box36647_0_gram61_checked : box36647_0_gram61.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram60_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram61_run (by decide +kernel)

private def box36647_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram60_right.bind (run row36647Orientation.signs 8 0x827387538792536263a132a1a381816082303120321082a9329785a6928698649382605286a18061506131208210321092a682a681a6a165806585948194a9846384a9649864916492546152605286a1506150213120321085a6a4654265a165216586a481946194986495649164))).map Grid.toRows)
private def box36647_0_gram62_run0 : Option (Grid 11) := box36647_0_gram62_run0Rows.map Grid.ofRows
private theorem box36647_0_gram62_run0_eq : (box36647_0_gram60_right.bind (run row36647Orientation.signs 8 0x827387538792536263a132a1a381816082303120321082a9329785a6928698649382605286a18061506131208210321092a682a681a6a165806585948194a9846384a9649864916492546152605286a1506150213120321085a6a4654265a165216586a481946194986495649164)) = box36647_0_gram62_run0 := by decide +kernel

private def box36647_0_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram62_run0.bind (run row36647Orientation.signs 8 0x827387538792536263a132a1a381816082303120321082a9329785a6928698649382605286a18061506131208210321092a682a681a6a165806585948194a9846384a9649864916492546152605286a1506150213120321085a6a4654265))).map Grid.toRows)
private def box36647_0_gram62_run8 : Option (Grid 11) := box36647_0_gram62_run8Rows.map Grid.ofRows
private theorem box36647_0_gram62_run8_eq : (box36647_0_gram62_run0.bind (run row36647Orientation.signs 8 0x827387538792536263a132a1a381816082303120321082a9329785a6928698649382605286a18061506131208210321092a682a681a6a165806585948194a9846384a9649864916492546152605286a1506150213120321085a6a4654265)) = box36647_0_gram62_run8 := by decide +kernel

private def box36647_0_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram62_run8.bind (run row36647Orientation.signs 8 0x827387538792536263a132a1a381816082303120321082a9329785a6928698649382605286a18061506131208210321092a682a681a6a165806585948194a9846384a96498649164925461526052))).map Grid.toRows)
private def box36647_0_gram62_run16 : Option (Grid 11) := box36647_0_gram62_run16Rows.map Grid.ofRows
private theorem box36647_0_gram62_run16_eq : (box36647_0_gram62_run8.bind (run row36647Orientation.signs 8 0x827387538792536263a132a1a381816082303120321082a9329785a6928698649382605286a18061506131208210321092a682a681a6a165806585948194a9846384a96498649164925461526052)) = box36647_0_gram62_run16 := by decide +kernel

private def box36647_0_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram62_run16.bind (run row36647Orientation.signs 8 0x827387538792536263a132a1a381816082303120321082a9329785a6928698649382605286a18061506131208210321092a682a681a6a165806585948194))).map Grid.toRows)
private def box36647_0_gram62_run24 : Option (Grid 11) := box36647_0_gram62_run24Rows.map Grid.ofRows
private theorem box36647_0_gram62_run24_eq : (box36647_0_gram62_run16.bind (run row36647Orientation.signs 8 0x827387538792536263a132a1a381816082303120321082a9329785a6928698649382605286a18061506131208210321092a682a681a6a165806585948194)) = box36647_0_gram62_run24 := by decide +kernel

private def box36647_0_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram62_run24.bind (run row36647Orientation.signs 8 0x827387538792536263a132a1a381816082303120321082a9329785a6928698649382605286a18061506131208210))).map Grid.toRows)
private def box36647_0_gram62_run32 : Option (Grid 11) := box36647_0_gram62_run32Rows.map Grid.ofRows
private theorem box36647_0_gram62_run32_eq : (box36647_0_gram62_run24.bind (run row36647Orientation.signs 8 0x827387538792536263a132a1a381816082303120321082a9329785a6928698649382605286a18061506131208210)) = box36647_0_gram62_run32 := by decide +kernel

private def box36647_0_gram62_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram62_run32.bind (run row36647Orientation.signs 8 0x827387538792536263a132a1a381816082303120321082a9329785a69286))).map Grid.toRows)
private def box36647_0_gram62_run40 : Option (Grid 11) := box36647_0_gram62_run40Rows.map Grid.ofRows
private theorem box36647_0_gram62_run40_eq : (box36647_0_gram62_run32.bind (run row36647Orientation.signs 8 0x827387538792536263a132a1a381816082303120321082a9329785a69286)) = box36647_0_gram62_run40 := by decide +kernel

private def box36647_0_gram62_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram62_run40.bind (run row36647Orientation.signs 7 0x827387538792536263a132a1a381))).map Grid.toRows)
private def box36647_0_gram62_run48 : Option (Grid 11) := box36647_0_gram62_run48Rows.map Grid.ofRows
private theorem box36647_0_gram62_run48_eq : (box36647_0_gram62_run40.bind (run row36647Orientation.signs 7 0x827387538792536263a132a1a381)) = box36647_0_gram62_run48 := by decide +kernel

private theorem box36647_0_gram62_run : box36647_0_gram60_right.bind (run row36647Orientation.signs 55 0x827387538792536263a132a1a381816082303120321082a9329785a6928698649382605286a18061506131208210321092a682a681a6a165806585948194a9846384a9649864916492546152605286a1506150213120321085a6a4654265a165216586a481946194986495649164) = box36647_0_gram62_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x827387538792536263a132a1a381816082303120321082a9329785a6928698649382605286a18061506131208210321092a682a681a6a165806585948194a9846384a9649864916492546152605286a1506150213120321085a6a4654265a165216586a481946194986495649164 box36647_0_gram62_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x827387538792536263a132a1a381816082303120321082a9329785a6928698649382605286a18061506131208210321092a682a681a6a165806585948194a9846384a9649864916492546152605286a1506150213120321085a6a4654265 box36647_0_gram62_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x827387538792536263a132a1a381816082303120321082a9329785a6928698649382605286a18061506131208210321092a682a681a6a165806585948194a9846384a96498649164925461526052 box36647_0_gram62_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x827387538792536263a132a1a381816082303120321082a9329785a6928698649382605286a18061506131208210321092a682a681a6a165806585948194 box36647_0_gram62_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x827387538792536263a132a1a381816082303120321082a9329785a6928698649382605286a18061506131208210 box36647_0_gram62_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x827387538792536263a132a1a381816082303120321082a9329785a69286 box36647_0_gram62_run40_eq (box36647_0_gram62_run48_eq))))))

def box36647_0_gram62 : Tree 11 := .close 55 0x827387538792536263a132a1a381816082303120321082a9329785a6928698649382605286a18061506131208210321092a682a681a6a165806585948194a9846384a9649864916492546152605286a1506150213120321085a6a4654265a165216586a481946194986495649164
private theorem box36647_0_gram62_checked : box36647_0_gram62.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram60_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram62_run (by decide +kernel)

def box36647_0_gram60 : Tree 11 := .split 15 0x61523120216586a461949154615242a621a6a465619495649154a4514051 4 6 (-168634836135958) box36647_0_gram61 box36647_0_gram62
private theorem box36647_0_gram60_checked : box36647_0_gram60.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram59_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram60_run box36647_0_gram60_left_eq box36647_0_gram60_right_eq box36647_0_gram61_checked box36647_0_gram62_checked

private theorem box36647_0_gram63_run : box36647_0_gram59_right.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram59_right :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram59_right

private def box36647_0_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram59_right 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram63_left : Option (Grid 11) := box36647_0_gram63_leftRows.map Grid.ofRows
private theorem box36647_0_gram63_left_eq : splitChild? row36647Orientation.signs box36647_0_gram59_right 0 0 4 6 (-168634836135958) false = box36647_0_gram63_left := by decide +kernel

private def box36647_0_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram59_right 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram63_right : Option (Grid 11) := box36647_0_gram63_rightRows.map Grid.ofRows
private theorem box36647_0_gram63_right_eq : splitChild? row36647Orientation.signs box36647_0_gram59_right 0 0 4 6 (-168634836135958) true = box36647_0_gram63_right := by decide +kernel

private def box36647_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram63_left.bind (run row36647Orientation.signs 8 0xa465a452615221a6426561949864915485a642a6a49686949564))).map Grid.toRows)
private def box36647_0_gram64_run0 : Option (Grid 11) := box36647_0_gram64_run0Rows.map Grid.ofRows
private theorem box36647_0_gram64_run0_eq : (box36647_0_gram63_left.bind (run row36647Orientation.signs 8 0xa465a452615221a6426561949864915485a642a6a49686949564)) = box36647_0_gram64_run0 := by decide +kernel

private def box36647_0_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram64_run0.bind (run row36647Orientation.signs 5 0xa465a452615221a64265))).map Grid.toRows)
private def box36647_0_gram64_run8 : Option (Grid 11) := box36647_0_gram64_run8Rows.map Grid.ofRows
private theorem box36647_0_gram64_run8_eq : (box36647_0_gram64_run0.bind (run row36647Orientation.signs 5 0xa465a452615221a64265)) = box36647_0_gram64_run8 := by decide +kernel

private theorem box36647_0_gram64_run : box36647_0_gram63_left.bind (run row36647Orientation.signs 13 0xa465a452615221a6426561949864915485a642a6a49686949564) = box36647_0_gram64_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0xa465a452615221a6426561949864915485a642a6a49686949564 box36647_0_gram64_run0_eq (box36647_0_gram64_run8_eq)

private def box36647_0_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram64_run8 0 0 4 5 (25564640403812) false).map Grid.toRows)
private def box36647_0_gram64_left : Option (Grid 11) := box36647_0_gram64_leftRows.map Grid.ofRows
private theorem box36647_0_gram64_left_eq : splitChild? row36647Orientation.signs box36647_0_gram64_run8 0 0 4 5 (25564640403812) false = box36647_0_gram64_left := by decide +kernel

private def box36647_0_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram64_run8 0 0 4 5 (25564640403812) true).map Grid.toRows)
private def box36647_0_gram64_right : Option (Grid 11) := box36647_0_gram64_rightRows.map Grid.ofRows
private theorem box36647_0_gram64_right_eq : splitChild? row36647Orientation.signs box36647_0_gram64_run8 0 0 4 5 (25564640403812) true = box36647_0_gram64_right := by decide +kernel

private def box36647_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram64_left.bind (run row36647Orientation.signs 8 0x40a84085a0848054408140518041a021502185a681a6a465a165869486546154215464526152425185a64265216586a4869485946194956498549154645242514051))).map Grid.toRows)
private def box36647_0_gram65_run0 : Option (Grid 11) := box36647_0_gram65_run0Rows.map Grid.ofRows
private theorem box36647_0_gram65_run0_eq : (box36647_0_gram64_left.bind (run row36647Orientation.signs 8 0x40a84085a0848054408140518041a021502185a681a6a465a165869486546154215464526152425185a64265216586a4869485946194956498549154645242514051)) = box36647_0_gram65_run0 := by decide +kernel

private def box36647_0_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram65_run0.bind (run row36647Orientation.signs 8 0x40a84085a0848054408140518041a021502185a681a6a465a165869486546154215464526152425185a64265216586a48694))).map Grid.toRows)
private def box36647_0_gram65_run8 : Option (Grid 11) := box36647_0_gram65_run8Rows.map Grid.ofRows
private theorem box36647_0_gram65_run8_eq : (box36647_0_gram65_run0.bind (run row36647Orientation.signs 8 0x40a84085a0848054408140518041a021502185a681a6a465a165869486546154215464526152425185a64265216586a48694)) = box36647_0_gram65_run8 := by decide +kernel

private def box36647_0_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram65_run8.bind (run row36647Orientation.signs 8 0x40a84085a0848054408140518041a021502185a681a6a465a1658694865461542154))).map Grid.toRows)
private def box36647_0_gram65_run16 : Option (Grid 11) := box36647_0_gram65_run16Rows.map Grid.ofRows
private theorem box36647_0_gram65_run16_eq : (box36647_0_gram65_run8.bind (run row36647Orientation.signs 8 0x40a84085a0848054408140518041a021502185a681a6a465a1658694865461542154)) = box36647_0_gram65_run16 := by decide +kernel

private def box36647_0_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram65_run16.bind (run row36647Orientation.signs 8 0x40a84085a0848054408140518041a0215021))).map Grid.toRows)
private def box36647_0_gram65_run24 : Option (Grid 11) := box36647_0_gram65_run24Rows.map Grid.ofRows
private theorem box36647_0_gram65_run24_eq : (box36647_0_gram65_run16.bind (run row36647Orientation.signs 8 0x40a84085a0848054408140518041a0215021)) = box36647_0_gram65_run24 := by decide +kernel

private def box36647_0_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram65_run24.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_0_gram65_run32 : Option (Grid 11) := box36647_0_gram65_run32Rows.map Grid.ofRows
private theorem box36647_0_gram65_run32_eq : (box36647_0_gram65_run24.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_0_gram65_run32 := by decide +kernel

private theorem box36647_0_gram65_run : box36647_0_gram64_left.bind (run row36647Orientation.signs 33 0x40a84085a0848054408140518041a021502185a681a6a465a165869486546154215464526152425185a64265216586a4869485946194956498549154645242514051) = box36647_0_gram65_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x40a84085a0848054408140518041a021502185a681a6a465a165869486546154215464526152425185a64265216586a4869485946194956498549154645242514051 box36647_0_gram65_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x40a84085a0848054408140518041a021502185a681a6a465a165869486546154215464526152425185a64265216586a48694 box36647_0_gram65_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x40a84085a0848054408140518041a021502185a681a6a465a1658694865461542154 box36647_0_gram65_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x40a84085a0848054408140518041a0215021 box36647_0_gram65_run24_eq (box36647_0_gram65_run32_eq))))

def box36647_0_gram65 : Tree 11 := .close 33 0x40a84085a0848054408140518041a021502185a681a6a465a165869486546154215464526152425185a64265216586a4869485946194956498549154645242514051
private theorem box36647_0_gram65_checked : box36647_0_gram65.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram64_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram65_run (by decide +kernel)

private def box36647_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram64_right.bind (run row36647Orientation.signs 8 0x542040a84085a08450848054408140518041a021502185a681a6a1658654615486a4869461949154215464526152425185a621a6a46542658694619495649154645242514051))).map Grid.toRows)
private def box36647_0_gram66_run0 : Option (Grid 11) := box36647_0_gram66_run0Rows.map Grid.ofRows
private theorem box36647_0_gram66_run0_eq : (box36647_0_gram64_right.bind (run row36647Orientation.signs 8 0x542040a84085a08450848054408140518041a021502185a681a6a1658654615486a4869461949154215464526152425185a621a6a46542658694619495649154645242514051)) = box36647_0_gram66_run0 := by decide +kernel

private def box36647_0_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram66_run0.bind (run row36647Orientation.signs 8 0x542040a84085a08450848054408140518041a021502185a681a6a1658654615486a4869461949154215464526152425185a621a6a465))).map Grid.toRows)
private def box36647_0_gram66_run8 : Option (Grid 11) := box36647_0_gram66_run8Rows.map Grid.ofRows
private theorem box36647_0_gram66_run8_eq : (box36647_0_gram66_run0.bind (run row36647Orientation.signs 8 0x542040a84085a08450848054408140518041a021502185a681a6a1658654615486a4869461949154215464526152425185a621a6a465)) = box36647_0_gram66_run8 := by decide +kernel

private def box36647_0_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram66_run8.bind (run row36647Orientation.signs 8 0x542040a84085a08450848054408140518041a021502185a681a6a1658654615486a486946194))).map Grid.toRows)
private def box36647_0_gram66_run16 : Option (Grid 11) := box36647_0_gram66_run16Rows.map Grid.ofRows
private theorem box36647_0_gram66_run16_eq : (box36647_0_gram66_run8.bind (run row36647Orientation.signs 8 0x542040a84085a08450848054408140518041a021502185a681a6a1658654615486a486946194)) = box36647_0_gram66_run16 := by decide +kernel

private def box36647_0_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram66_run16.bind (run row36647Orientation.signs 8 0x542040a84085a08450848054408140518041a0215021))).map Grid.toRows)
private def box36647_0_gram66_run24 : Option (Grid 11) := box36647_0_gram66_run24Rows.map Grid.ofRows
private theorem box36647_0_gram66_run24_eq : (box36647_0_gram66_run16.bind (run row36647Orientation.signs 8 0x542040a84085a08450848054408140518041a0215021)) = box36647_0_gram66_run24 := by decide +kernel

private def box36647_0_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram66_run24.bind (run row36647Orientation.signs 3 0x542040a84085))).map Grid.toRows)
private def box36647_0_gram66_run32 : Option (Grid 11) := box36647_0_gram66_run32Rows.map Grid.ofRows
private theorem box36647_0_gram66_run32_eq : (box36647_0_gram66_run24.bind (run row36647Orientation.signs 3 0x542040a84085)) = box36647_0_gram66_run32 := by decide +kernel

private theorem box36647_0_gram66_run : box36647_0_gram64_right.bind (run row36647Orientation.signs 35 0x542040a84085a08450848054408140518041a021502185a681a6a1658654615486a4869461949154215464526152425185a621a6a46542658694619495649154645242514051) = box36647_0_gram66_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x542040a84085a08450848054408140518041a021502185a681a6a1658654615486a4869461949154215464526152425185a621a6a46542658694619495649154645242514051 box36647_0_gram66_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x542040a84085a08450848054408140518041a021502185a681a6a1658654615486a4869461949154215464526152425185a621a6a465 box36647_0_gram66_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x542040a84085a08450848054408140518041a021502185a681a6a1658654615486a486946194 box36647_0_gram66_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x542040a84085a08450848054408140518041a0215021 box36647_0_gram66_run24_eq (box36647_0_gram66_run32_eq))))

def box36647_0_gram66 : Tree 11 := .close 35 0x542040a84085a08450848054408140518041a021502185a681a6a1658654615486a4869461949154215464526152425185a621a6a46542658694619495649154645242514051
private theorem box36647_0_gram66_checked : box36647_0_gram66.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram64_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram66_run (by decide +kernel)

def box36647_0_gram64 : Tree 11 := .split 13 0xa465a452615221a6426561949864915485a642a6a49686949564 4 5 (25564640403812) box36647_0_gram65 box36647_0_gram66
private theorem box36647_0_gram64_checked : box36647_0_gram64.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram63_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram64_run box36647_0_gram64_left_eq box36647_0_gram64_right_eq box36647_0_gram65_checked box36647_0_gram66_checked

private def box36647_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram63_right.bind (run row36647Orientation.signs 6 0x6542425142a621a6a4656194))).map Grid.toRows)
private def box36647_0_gram67_run0 : Option (Grid 11) := box36647_0_gram67_run0Rows.map Grid.ofRows
private theorem box36647_0_gram67_run0_eq : (box36647_0_gram63_right.bind (run row36647Orientation.signs 6 0x6542425142a621a6a4656194)) = box36647_0_gram67_run0 := by decide +kernel

private theorem box36647_0_gram67_run : box36647_0_gram63_right.bind (run row36647Orientation.signs 6 0x6542425142a621a6a4656194) = box36647_0_gram67_run0 :=
  box36647_0_gram67_run0_eq

def box36647_0_gram67 : Tree 11 := .close 6 0x6542425142a621a6a4656194
private theorem box36647_0_gram67_checked : box36647_0_gram67.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram63_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram67_run (by decide +kernel)

def box36647_0_gram63 : Tree 11 := .split 0 0x0 4 6 (-168634836135958) box36647_0_gram64 box36647_0_gram67
private theorem box36647_0_gram63_checked : box36647_0_gram63.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram59_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram63_run box36647_0_gram63_left_eq box36647_0_gram63_right_eq box36647_0_gram64_checked box36647_0_gram67_checked

def box36647_0_gram59 : Tree 11 := .split 3 0xa052a2655062 4 5 (12558258973617) box36647_0_gram60 box36647_0_gram63
private theorem box36647_0_gram59_checked : box36647_0_gram59.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram51_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram59_run box36647_0_gram59_left_eq box36647_0_gram59_right_eq box36647_0_gram60_checked box36647_0_gram63_checked

def box36647_0_gram51 : Tree 11 := .split 2 0xa4968694 5 6 (116609310415177) box36647_0_gram52 box36647_0_gram59
private theorem box36647_0_gram51_checked : box36647_0_gram51.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram50_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram51_run box36647_0_gram51_left_eq box36647_0_gram51_right_eq box36647_0_gram52_checked box36647_0_gram59_checked

private def box36647_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram50_right.bind (run row36647Orientation.signs 6 0xa452615221a6426542a66194))).map Grid.toRows)
private def box36647_0_gram68_run0 : Option (Grid 11) := box36647_0_gram68_run0Rows.map Grid.ofRows
private theorem box36647_0_gram68_run0_eq : (box36647_0_gram50_right.bind (run row36647Orientation.signs 6 0xa452615221a6426542a66194)) = box36647_0_gram68_run0 := by decide +kernel

private theorem box36647_0_gram68_run : box36647_0_gram50_right.bind (run row36647Orientation.signs 6 0xa452615221a6426542a66194) = box36647_0_gram68_run0 :=
  box36647_0_gram68_run0_eq

private def box36647_0_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram68_run0 0 0 4 6 (-116609310415178) false).map Grid.toRows)
private def box36647_0_gram68_left : Option (Grid 11) := box36647_0_gram68_leftRows.map Grid.ofRows
private theorem box36647_0_gram68_left_eq : splitChild? row36647Orientation.signs box36647_0_gram68_run0 0 0 4 6 (-116609310415178) false = box36647_0_gram68_left := by decide +kernel

private def box36647_0_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram68_run0 0 0 4 6 (-116609310415178) true).map Grid.toRows)
private def box36647_0_gram68_right : Option (Grid 11) := box36647_0_gram68_rightRows.map Grid.ofRows
private theorem box36647_0_gram68_right_eq : splitChild? row36647Orientation.signs box36647_0_gram68_run0 0 0 4 6 (-116609310415178) true = box36647_0_gram68_right := by decide +kernel

private def box36647_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram68_left.bind (run row36647Orientation.signs 8 0x63213290923021303120329892862186829382738792938293726381321082a99286a96498648273879286a19041823031203210928698648164615286a1a46192614051502182303120321082a6216561946384916486a19186816486a498646152a46131202165615221a6619491549564))).map Grid.toRows)
private def box36647_0_gram69_run0 : Option (Grid 11) := box36647_0_gram69_run0Rows.map Grid.ofRows
private theorem box36647_0_gram69_run0_eq : (box36647_0_gram68_left.bind (run row36647Orientation.signs 8 0x63213290923021303120329892862186829382738792938293726381321082a99286a96498648273879286a19041823031203210928698648164615286a1a46192614051502182303120321082a6216561946384916486a19186816486a498646152a46131202165615221a6619491549564)) = box36647_0_gram69_run0 := by decide +kernel

private def box36647_0_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram69_run0.bind (run row36647Orientation.signs 8 0x63213290923021303120329892862186829382738792938293726381321082a99286a96498648273879286a19041823031203210928698648164615286a1a46192614051502182303120321082a6216561946384916486a19186816486a498646152))).map Grid.toRows)
private def box36647_0_gram69_run8 : Option (Grid 11) := box36647_0_gram69_run8Rows.map Grid.ofRows
private theorem box36647_0_gram69_run8_eq : (box36647_0_gram69_run0.bind (run row36647Orientation.signs 8 0x63213290923021303120329892862186829382738792938293726381321082a99286a96498648273879286a19041823031203210928698648164615286a1a46192614051502182303120321082a6216561946384916486a19186816486a498646152)) = box36647_0_gram69_run8 := by decide +kernel

private def box36647_0_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram69_run8.bind (run row36647Orientation.signs 8 0x63213290923021303120329892862186829382738792938293726381321082a99286a96498648273879286a19041823031203210928698648164615286a1a46192614051502182303120321082a621656194))).map Grid.toRows)
private def box36647_0_gram69_run16 : Option (Grid 11) := box36647_0_gram69_run16Rows.map Grid.ofRows
private theorem box36647_0_gram69_run16_eq : (box36647_0_gram69_run8.bind (run row36647Orientation.signs 8 0x63213290923021303120329892862186829382738792938293726381321082a99286a96498648273879286a19041823031203210928698648164615286a1a46192614051502182303120321082a621656194)) = box36647_0_gram69_run16 := by decide +kernel

private def box36647_0_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram69_run16.bind (run row36647Orientation.signs 8 0x63213290923021303120329892862186829382738792938293726381321082a99286a96498648273879286a19041823031203210928698648164615286a1a4619261))).map Grid.toRows)
private def box36647_0_gram69_run24 : Option (Grid 11) := box36647_0_gram69_run24Rows.map Grid.ofRows
private theorem box36647_0_gram69_run24_eq : (box36647_0_gram69_run16.bind (run row36647Orientation.signs 8 0x63213290923021303120329892862186829382738792938293726381321082a99286a96498648273879286a19041823031203210928698648164615286a1a4619261)) = box36647_0_gram69_run24 := by decide +kernel

private def box36647_0_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram69_run24.bind (run row36647Orientation.signs 8 0x63213290923021303120329892862186829382738792938293726381321082a99286a96498648273879286a1904182303120))).map Grid.toRows)
private def box36647_0_gram69_run32 : Option (Grid 11) := box36647_0_gram69_run32Rows.map Grid.ofRows
private theorem box36647_0_gram69_run32_eq : (box36647_0_gram69_run24.bind (run row36647Orientation.signs 8 0x63213290923021303120329892862186829382738792938293726381321082a99286a96498648273879286a1904182303120)) = box36647_0_gram69_run32 := by decide +kernel

private def box36647_0_gram69_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram69_run32.bind (run row36647Orientation.signs 8 0x63213290923021303120329892862186829382738792938293726381321082a99286))).map Grid.toRows)
private def box36647_0_gram69_run40 : Option (Grid 11) := box36647_0_gram69_run40Rows.map Grid.ofRows
private theorem box36647_0_gram69_run40_eq : (box36647_0_gram69_run32.bind (run row36647Orientation.signs 8 0x63213290923021303120329892862186829382738792938293726381321082a99286)) = box36647_0_gram69_run40 := by decide +kernel

private def box36647_0_gram69_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram69_run40.bind (run row36647Orientation.signs 8 0x632132909230213031203298928621868293))).map Grid.toRows)
private def box36647_0_gram69_run48 : Option (Grid 11) := box36647_0_gram69_run48Rows.map Grid.ofRows
private theorem box36647_0_gram69_run48_eq : (box36647_0_gram69_run40.bind (run row36647Orientation.signs 8 0x632132909230213031203298928621868293)) = box36647_0_gram69_run48 := by decide +kernel

private def box36647_0_gram69_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram69_run48.bind (run row36647Orientation.signs 1 0x6321))).map Grid.toRows)
private def box36647_0_gram69_run56 : Option (Grid 11) := box36647_0_gram69_run56Rows.map Grid.ofRows
private theorem box36647_0_gram69_run56_eq : (box36647_0_gram69_run48.bind (run row36647Orientation.signs 1 0x6321)) = box36647_0_gram69_run56 := by decide +kernel

private theorem box36647_0_gram69_run : box36647_0_gram68_left.bind (run row36647Orientation.signs 57 0x63213290923021303120329892862186829382738792938293726381321082a99286a96498648273879286a19041823031203210928698648164615286a1a46192614051502182303120321082a6216561946384916486a19186816486a498646152a46131202165615221a6619491549564) = box36647_0_gram69_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x63213290923021303120329892862186829382738792938293726381321082a99286a96498648273879286a19041823031203210928698648164615286a1a46192614051502182303120321082a6216561946384916486a19186816486a498646152a46131202165615221a6619491549564 box36647_0_gram69_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x63213290923021303120329892862186829382738792938293726381321082a99286a96498648273879286a19041823031203210928698648164615286a1a46192614051502182303120321082a6216561946384916486a19186816486a498646152 box36647_0_gram69_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x63213290923021303120329892862186829382738792938293726381321082a99286a96498648273879286a19041823031203210928698648164615286a1a46192614051502182303120321082a621656194 box36647_0_gram69_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x63213290923021303120329892862186829382738792938293726381321082a99286a96498648273879286a19041823031203210928698648164615286a1a4619261 box36647_0_gram69_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x63213290923021303120329892862186829382738792938293726381321082a99286a96498648273879286a1904182303120 box36647_0_gram69_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x63213290923021303120329892862186829382738792938293726381321082a99286 box36647_0_gram69_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x632132909230213031203298928621868293 box36647_0_gram69_run48_eq (box36647_0_gram69_run56_eq)))))))

def box36647_0_gram69 : Tree 11 := .close 57 0x63213290923021303120329892862186829382738792938293726381321082a99286a96498648273879286a19041823031203210928698648164615286a1a46192614051502182303120321082a6216561946384916486a19186816486a498646152a46131202165615221a6619491549564
private theorem box36647_0_gram69_checked : box36647_0_gram69.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram68_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram69_run (by decide +kernel)

private def box36647_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram68_right.bind (run row36647Orientation.signs 8 0x70547083807387927492809250629041604182108296928682a598648164605486a1405185415021823032102165619491648164312091a6216586a46194a96491546152a46121a661949564))).map Grid.toRows)
private def box36647_0_gram70_run0 : Option (Grid 11) := box36647_0_gram70_run0Rows.map Grid.ofRows
private theorem box36647_0_gram70_run0_eq : (box36647_0_gram68_right.bind (run row36647Orientation.signs 8 0x70547083807387927492809250629041604182108296928682a598648164605486a1405185415021823032102165619491648164312091a6216586a46194a96491546152a46121a661949564)) = box36647_0_gram70_run0 := by decide +kernel

private def box36647_0_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram70_run0.bind (run row36647Orientation.signs 8 0x70547083807387927492809250629041604182108296928682a598648164605486a1405185415021823032102165619491648164312091a6216586a4))).map Grid.toRows)
private def box36647_0_gram70_run8 : Option (Grid 11) := box36647_0_gram70_run8Rows.map Grid.ofRows
private theorem box36647_0_gram70_run8_eq : (box36647_0_gram70_run0.bind (run row36647Orientation.signs 8 0x70547083807387927492809250629041604182108296928682a598648164605486a1405185415021823032102165619491648164312091a6216586a4)) = box36647_0_gram70_run8 := by decide +kernel

private def box36647_0_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram70_run8.bind (run row36647Orientation.signs 8 0x70547083807387927492809250629041604182108296928682a598648164605486a140518541502182303210))).map Grid.toRows)
private def box36647_0_gram70_run16 : Option (Grid 11) := box36647_0_gram70_run16Rows.map Grid.ofRows
private theorem box36647_0_gram70_run16_eq : (box36647_0_gram70_run8.bind (run row36647Orientation.signs 8 0x70547083807387927492809250629041604182108296928682a598648164605486a140518541502182303210)) = box36647_0_gram70_run16 := by decide +kernel

private def box36647_0_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram70_run16.bind (run row36647Orientation.signs 8 0x70547083807387927492809250629041604182108296928682a59864))).map Grid.toRows)
private def box36647_0_gram70_run24 : Option (Grid 11) := box36647_0_gram70_run24Rows.map Grid.ofRows
private theorem box36647_0_gram70_run24_eq : (box36647_0_gram70_run16.bind (run row36647Orientation.signs 8 0x70547083807387927492809250629041604182108296928682a59864)) = box36647_0_gram70_run24 := by decide +kernel

private def box36647_0_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram70_run24.bind (run row36647Orientation.signs 6 0x705470838073879274928092))).map Grid.toRows)
private def box36647_0_gram70_run32 : Option (Grid 11) := box36647_0_gram70_run32Rows.map Grid.ofRows
private theorem box36647_0_gram70_run32_eq : (box36647_0_gram70_run24.bind (run row36647Orientation.signs 6 0x705470838073879274928092)) = box36647_0_gram70_run32 := by decide +kernel

private theorem box36647_0_gram70_run : box36647_0_gram68_right.bind (run row36647Orientation.signs 38 0x70547083807387927492809250629041604182108296928682a598648164605486a1405185415021823032102165619491648164312091a6216586a46194a96491546152a46121a661949564) = box36647_0_gram70_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x70547083807387927492809250629041604182108296928682a598648164605486a1405185415021823032102165619491648164312091a6216586a46194a96491546152a46121a661949564 box36647_0_gram70_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x70547083807387927492809250629041604182108296928682a598648164605486a1405185415021823032102165619491648164312091a6216586a4 box36647_0_gram70_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x70547083807387927492809250629041604182108296928682a598648164605486a140518541502182303210 box36647_0_gram70_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x70547083807387927492809250629041604182108296928682a59864 box36647_0_gram70_run24_eq (box36647_0_gram70_run32_eq))))

def box36647_0_gram70 : Tree 11 := .close 38 0x70547083807387927492809250629041604182108296928682a598648164605486a1405185415021823032102165619491648164312091a6216586a46194a96491546152a46121a661949564
private theorem box36647_0_gram70_checked : box36647_0_gram70.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram68_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram70_run (by decide +kernel)

def box36647_0_gram68 : Tree 11 := .split 6 0xa452615221a6426542a66194 4 6 (-116609310415178) box36647_0_gram69 box36647_0_gram70
private theorem box36647_0_gram68_checked : box36647_0_gram68.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram50_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram68_run box36647_0_gram68_left_eq box36647_0_gram68_right_eq box36647_0_gram69_checked box36647_0_gram70_checked

def box36647_0_gram50 : Tree 11 := .split 2 0x91544251 4 6 (-142622073275568) box36647_0_gram51 box36647_0_gram68
theorem box36647_0_gram50_checked : box36647_0_gram50.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram49_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram50_run box36647_0_gram50_left_eq box36647_0_gram50_right_eq box36647_0_gram51_checked box36647_0_gram68_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
