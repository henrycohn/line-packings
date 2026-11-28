module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_4_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram83_right.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_4_gram181_run0 : Option (Grid 11) := box36647_4_gram181_run0Rows.map Grid.ofRows
private theorem box36647_4_gram181_run0_eq : (box36647_4_gram83_right.bind (run row36647Orientation.signs 1 0x6194)) = box36647_4_gram181_run0 := by decide +kernel

private theorem box36647_4_gram181_run : box36647_4_gram83_right.bind (run row36647Orientation.signs 1 0x6194) = box36647_4_gram181_run0 :=
  box36647_4_gram181_run0_eq

private def box36647_4_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram181_run0 0 0 5 6 (145103347932143) false).map Grid.toRows)
private def box36647_4_gram181_left : Option (Grid 11) := box36647_4_gram181_leftRows.map Grid.ofRows
private theorem box36647_4_gram181_left_eq : splitChild? row36647Orientation.signs box36647_4_gram181_run0 0 0 5 6 (145103347932143) false = box36647_4_gram181_left := by decide +kernel

private def box36647_4_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram181_run0 0 0 5 6 (145103347932143) true).map Grid.toRows)
private def box36647_4_gram181_right : Option (Grid 11) := box36647_4_gram181_rightRows.map Grid.ofRows
private theorem box36647_4_gram181_right_eq : splitChild? row36647Orientation.signs box36647_4_gram181_run0 0 0 5 6 (145103347932143) true = box36647_4_gram181_right := by decide +kernel

private def box36647_4_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram181_left.bind (run row36647Orientation.signs 7 0x615221a64265615242a621a5a265))).map Grid.toRows)
private def box36647_4_gram182_run0 : Option (Grid 11) := box36647_4_gram182_run0Rows.map Grid.ofRows
private theorem box36647_4_gram182_run0_eq : (box36647_4_gram181_left.bind (run row36647Orientation.signs 7 0x615221a64265615242a621a5a265)) = box36647_4_gram182_run0 := by decide +kernel

private theorem box36647_4_gram182_run : box36647_4_gram181_left.bind (run row36647Orientation.signs 7 0x615221a64265615242a621a5a265) = box36647_4_gram182_run0 :=
  box36647_4_gram182_run0_eq

private def box36647_4_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram182_run0 0 0 4 6 (-119471492268052) false).map Grid.toRows)
private def box36647_4_gram182_left : Option (Grid 11) := box36647_4_gram182_leftRows.map Grid.ofRows
private theorem box36647_4_gram182_left_eq : splitChild? row36647Orientation.signs box36647_4_gram182_run0 0 0 4 6 (-119471492268052) false = box36647_4_gram182_left := by decide +kernel

private def box36647_4_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram182_run0 0 0 4 6 (-119471492268052) true).map Grid.toRows)
private def box36647_4_gram182_right : Option (Grid 11) := box36647_4_gram182_rightRows.map Grid.ofRows
private theorem box36647_4_gram182_right_eq : splitChild? row36647Orientation.signs box36647_4_gram182_run0 0 0 4 6 (-119471492268052) true = box36647_4_gram182_right := by decide +kernel

private def box36647_4_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram182_left.bind (run row36647Orientation.signs 6 0x615221a66194915498649564))).map Grid.toRows)
private def box36647_4_gram183_run0 : Option (Grid 11) := box36647_4_gram183_run0Rows.map Grid.ofRows
private theorem box36647_4_gram183_run0_eq : (box36647_4_gram182_left.bind (run row36647Orientation.signs 6 0x615221a66194915498649564)) = box36647_4_gram183_run0 := by decide +kernel

private theorem box36647_4_gram183_run : box36647_4_gram182_left.bind (run row36647Orientation.signs 6 0x615221a66194915498649564) = box36647_4_gram183_run0 :=
  box36647_4_gram183_run0_eq

private def box36647_4_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram183_run0 0 0 4 5 (16944069611682) false).map Grid.toRows)
private def box36647_4_gram183_left : Option (Grid 11) := box36647_4_gram183_leftRows.map Grid.ofRows
private theorem box36647_4_gram183_left_eq : splitChild? row36647Orientation.signs box36647_4_gram183_run0 0 0 4 5 (16944069611682) false = box36647_4_gram183_left := by decide +kernel

private def box36647_4_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram183_run0 0 0 4 5 (16944069611682) true).map Grid.toRows)
private def box36647_4_gram183_right : Option (Grid 11) := box36647_4_gram183_rightRows.map Grid.ofRows
private theorem box36647_4_gram183_right_eq : splitChild? row36647Orientation.signs box36647_4_gram183_run0 0 0 4 5 (16944069611682) true = box36647_4_gram183_right := by decide +kernel

private def box36647_4_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram183_left.bind (run row36647Orientation.signs 7 0x6152502121658194619491649154))).map Grid.toRows)
private def box36647_4_gram184_run0 : Option (Grid 11) := box36647_4_gram184_run0Rows.map Grid.ofRows
private theorem box36647_4_gram184_run0_eq : (box36647_4_gram183_left.bind (run row36647Orientation.signs 7 0x6152502121658194619491649154)) = box36647_4_gram184_run0 := by decide +kernel

private theorem box36647_4_gram184_run : box36647_4_gram183_left.bind (run row36647Orientation.signs 7 0x6152502121658194619491649154) = box36647_4_gram184_run0 :=
  box36647_4_gram184_run0_eq

private def box36647_4_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram184_run0 0 0 5 6 (119471492268051) false).map Grid.toRows)
private def box36647_4_gram184_left : Option (Grid 11) := box36647_4_gram184_leftRows.map Grid.ofRows
private theorem box36647_4_gram184_left_eq : splitChild? row36647Orientation.signs box36647_4_gram184_run0 0 0 5 6 (119471492268051) false = box36647_4_gram184_left := by decide +kernel

private def box36647_4_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram184_run0 0 0 5 6 (119471492268051) true).map Grid.toRows)
private def box36647_4_gram184_right : Option (Grid 11) := box36647_4_gram184_rightRows.map Grid.ofRows
private theorem box36647_4_gram184_right_eq : splitChild? row36647Orientation.signs box36647_4_gram184_run0 0 0 5 6 (119471492268051) true = box36647_4_gram184_right := by decide +kernel

private def box36647_4_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram184_left.bind (run row36647Orientation.signs 8 0xa73232a1a38181a0a790a960a750314081304310a210321043a840a8a098809670838792a062506260528061506190416041402131208210421032108065a964986481649254605286a1506140515021312042a682a5a465a265a165216595648564916481646152))).map Grid.toRows)
private def box36647_4_gram185_run0 : Option (Grid 11) := box36647_4_gram185_run0Rows.map Grid.ofRows
private theorem box36647_4_gram185_run0_eq : (box36647_4_gram184_left.bind (run row36647Orientation.signs 8 0xa73232a1a38181a0a790a960a750314081304310a210321043a840a8a098809670838792a062506260528061506190416041402131208210421032108065a964986481649254605286a1506140515021312042a682a5a465a265a165216595648564916481646152)) = box36647_4_gram185_run0 := by decide +kernel

private def box36647_4_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram185_run0.bind (run row36647Orientation.signs 8 0xa73232a1a38181a0a790a960a750314081304310a210321043a840a8a098809670838792a062506260528061506190416041402131208210421032108065a964986481649254605286a1506140515021312042a682a5a465))).map Grid.toRows)
private def box36647_4_gram185_run8 : Option (Grid 11) := box36647_4_gram185_run8Rows.map Grid.ofRows
private theorem box36647_4_gram185_run8_eq : (box36647_4_gram185_run0.bind (run row36647Orientation.signs 8 0xa73232a1a38181a0a790a960a750314081304310a210321043a840a8a098809670838792a062506260528061506190416041402131208210421032108065a964986481649254605286a1506140515021312042a682a5a465)) = box36647_4_gram185_run8 := by decide +kernel

private def box36647_4_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram185_run8.bind (run row36647Orientation.signs 8 0xa73232a1a38181a0a790a960a750314081304310a210321043a840a8a098809670838792a062506260528061506190416041402131208210421032108065a9649864816492546052))).map Grid.toRows)
private def box36647_4_gram185_run16 : Option (Grid 11) := box36647_4_gram185_run16Rows.map Grid.ofRows
private theorem box36647_4_gram185_run16_eq : (box36647_4_gram185_run8.bind (run row36647Orientation.signs 8 0xa73232a1a38181a0a790a960a750314081304310a210321043a840a8a098809670838792a062506260528061506190416041402131208210421032108065a9649864816492546052)) = box36647_4_gram185_run16 := by decide +kernel

private def box36647_4_gram185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram185_run16.bind (run row36647Orientation.signs 8 0xa73232a1a38181a0a790a960a750314081304310a210321043a840a8a098809670838792a062506260528061506190416041402131208210))).map Grid.toRows)
private def box36647_4_gram185_run24 : Option (Grid 11) := box36647_4_gram185_run24Rows.map Grid.ofRows
private theorem box36647_4_gram185_run24_eq : (box36647_4_gram185_run16.bind (run row36647Orientation.signs 8 0xa73232a1a38181a0a790a960a750314081304310a210321043a840a8a098809670838792a062506260528061506190416041402131208210)) = box36647_4_gram185_run24 := by decide +kernel

private def box36647_4_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram185_run24.bind (run row36647Orientation.signs 8 0xa73232a1a38181a0a790a960a750314081304310a210321043a840a8a098809670838792a0625062))).map Grid.toRows)
private def box36647_4_gram185_run32 : Option (Grid 11) := box36647_4_gram185_run32Rows.map Grid.ofRows
private theorem box36647_4_gram185_run32_eq : (box36647_4_gram185_run24.bind (run row36647Orientation.signs 8 0xa73232a1a38181a0a790a960a750314081304310a210321043a840a8a098809670838792a0625062)) = box36647_4_gram185_run32 := by decide +kernel

private def box36647_4_gram185_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram185_run32.bind (run row36647Orientation.signs 8 0xa73232a1a38181a0a790a960a750314081304310a2103210))).map Grid.toRows)
private def box36647_4_gram185_run40 : Option (Grid 11) := box36647_4_gram185_run40Rows.map Grid.ofRows
private theorem box36647_4_gram185_run40_eq : (box36647_4_gram185_run32.bind (run row36647Orientation.signs 8 0xa73232a1a38181a0a790a960a750314081304310a2103210)) = box36647_4_gram185_run40 := by decide +kernel

private def box36647_4_gram185_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram185_run40.bind (run row36647Orientation.signs 4 0xa73232a1a38181a0))).map Grid.toRows)
private def box36647_4_gram185_run48 : Option (Grid 11) := box36647_4_gram185_run48Rows.map Grid.ofRows
private theorem box36647_4_gram185_run48_eq : (box36647_4_gram185_run40.bind (run row36647Orientation.signs 4 0xa73232a1a38181a0)) = box36647_4_gram185_run48 := by decide +kernel

private theorem box36647_4_gram185_run : box36647_4_gram184_left.bind (run row36647Orientation.signs 52 0xa73232a1a38181a0a790a960a750314081304310a210321043a840a8a098809670838792a062506260528061506190416041402131208210421032108065a964986481649254605286a1506140515021312042a682a5a465a265a165216595648564916481646152) = box36647_4_gram185_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0xa73232a1a38181a0a790a960a750314081304310a210321043a840a8a098809670838792a062506260528061506190416041402131208210421032108065a964986481649254605286a1506140515021312042a682a5a465a265a165216595648564916481646152 box36647_4_gram185_run0_eq (run_from_eq row36647Orientation.signs 8 36 0xa73232a1a38181a0a790a960a750314081304310a210321043a840a8a098809670838792a062506260528061506190416041402131208210421032108065a964986481649254605286a1506140515021312042a682a5a465 box36647_4_gram185_run8_eq (run_from_eq row36647Orientation.signs 8 28 0xa73232a1a38181a0a790a960a750314081304310a210321043a840a8a098809670838792a062506260528061506190416041402131208210421032108065a9649864816492546052 box36647_4_gram185_run16_eq (run_from_eq row36647Orientation.signs 8 20 0xa73232a1a38181a0a790a960a750314081304310a210321043a840a8a098809670838792a062506260528061506190416041402131208210 box36647_4_gram185_run24_eq (run_from_eq row36647Orientation.signs 8 12 0xa73232a1a38181a0a790a960a750314081304310a210321043a840a8a098809670838792a0625062 box36647_4_gram185_run32_eq (run_from_eq row36647Orientation.signs 8 4 0xa73232a1a38181a0a790a960a750314081304310a2103210 box36647_4_gram185_run40_eq (box36647_4_gram185_run48_eq))))))

def box36647_4_gram185 : Tree 11 := .close 52 0xa73232a1a38181a0a790a960a750314081304310a210321043a840a8a098809670838792a062506260528061506190416041402131208210421032108065a964986481649254605286a1506140515021312042a682a5a465a265a165216595648564916481646152
private theorem box36647_4_gram185_checked : box36647_4_gram185.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram184_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram185_run (by decide +kernel)

private def box36647_4_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram184_right.bind (run row36647Orientation.signs 8 0x40a88096a0659864a0625062605286a1506190416041a46540658164615260525061))).map Grid.toRows)
private def box36647_4_gram186_run0 : Option (Grid 11) := box36647_4_gram186_run0Rows.map Grid.ofRows
private theorem box36647_4_gram186_run0_eq : (box36647_4_gram184_right.bind (run row36647Orientation.signs 8 0x40a88096a0659864a0625062605286a1506190416041a46540658164615260525061)) = box36647_4_gram186_run0 := by decide +kernel

private def box36647_4_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram186_run0.bind (run row36647Orientation.signs 8 0x40a88096a0659864a0625062605286a15061))).map Grid.toRows)
private def box36647_4_gram186_run8 : Option (Grid 11) := box36647_4_gram186_run8Rows.map Grid.ofRows
private theorem box36647_4_gram186_run8_eq : (box36647_4_gram186_run0.bind (run row36647Orientation.signs 8 0x40a88096a0659864a0625062605286a15061)) = box36647_4_gram186_run8 := by decide +kernel

private def box36647_4_gram186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram186_run8.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_4_gram186_run16 : Option (Grid 11) := box36647_4_gram186_run16Rows.map Grid.ofRows
private theorem box36647_4_gram186_run16_eq : (box36647_4_gram186_run8.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_4_gram186_run16 := by decide +kernel

private theorem box36647_4_gram186_run : box36647_4_gram184_right.bind (run row36647Orientation.signs 17 0x40a88096a0659864a0625062605286a1506190416041a46540658164615260525061) = box36647_4_gram186_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x40a88096a0659864a0625062605286a1506190416041a46540658164615260525061 box36647_4_gram186_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x40a88096a0659864a0625062605286a15061 box36647_4_gram186_run8_eq (box36647_4_gram186_run16_eq))

def box36647_4_gram186 : Tree 11 := .close 17 0x40a88096a0659864a0625062605286a1506190416041a46540658164615260525061
private theorem box36647_4_gram186_checked : box36647_4_gram186.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram184_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram186_run (by decide +kernel)

def box36647_4_gram184 : Tree 11 := .split 7 0x6152502121658194619491649154 5 6 (119471492268051) box36647_4_gram185 box36647_4_gram186
private theorem box36647_4_gram184_checked : box36647_4_gram184.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram183_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram184_run box36647_4_gram184_left_eq box36647_4_gram184_right_eq box36647_4_gram185_checked box36647_4_gram186_checked

private def box36647_4_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram183_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_4_gram187_run0 : Option (Grid 11) := box36647_4_gram187_run0Rows.map Grid.ofRows
private theorem box36647_4_gram187_run0_eq : (box36647_4_gram183_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_4_gram187_run0 := by decide +kernel

private theorem box36647_4_gram187_run : box36647_4_gram183_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_4_gram187_run0 :=
  box36647_4_gram187_run0_eq

def box36647_4_gram187 : Tree 11 := .close 2 0x65424251
private theorem box36647_4_gram187_checked : box36647_4_gram187.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram183_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram187_run (by decide +kernel)

def box36647_4_gram183 : Tree 11 := .split 6 0x615221a66194915498649564 4 5 (16944069611682) box36647_4_gram184 box36647_4_gram187
private theorem box36647_4_gram183_checked : box36647_4_gram183.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram182_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram183_run box36647_4_gram183_left_eq box36647_4_gram183_right_eq box36647_4_gram184_checked box36647_4_gram187_checked

private def box36647_4_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram182_right.bind (run row36647Orientation.signs 8 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230321092869186986486a1405150218230312032102165619463849164816461523120918682a5216586a461948164a46191a686a4a964986485646152a46121a686a461949154615221a6a46561949564))).map Grid.toRows)
private def box36647_4_gram188_run0 : Option (Grid 11) := box36647_4_gram188_run0Rows.map Grid.ofRows
private theorem box36647_4_gram188_run0_eq : (box36647_4_gram182_right.bind (run row36647Orientation.signs 8 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230321092869186986486a1405150218230312032102165619463849164816461523120918682a5216586a461948164a46191a686a4a964986485646152a46121a686a461949154615221a6a46561949564)) = box36647_4_gram188_run0 := by decide +kernel

private def box36647_4_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram188_run0.bind (run row36647Orientation.signs 8 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230321092869186986486a1405150218230312032102165619463849164816461523120918682a5216586a461948164a46191a686a4a964986485646152a46121a6))).map Grid.toRows)
private def box36647_4_gram188_run8 : Option (Grid 11) := box36647_4_gram188_run8Rows.map Grid.ofRows
private theorem box36647_4_gram188_run8_eq : (box36647_4_gram188_run0.bind (run row36647Orientation.signs 8 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230321092869186986486a1405150218230312032102165619463849164816461523120918682a5216586a461948164a46191a686a4a964986485646152a46121a6)) = box36647_4_gram188_run8 := by decide +kernel

private def box36647_4_gram188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram188_run8.bind (run row36647Orientation.signs 8 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230321092869186986486a1405150218230312032102165619463849164816461523120918682a5216586a461948164a461))).map Grid.toRows)
private def box36647_4_gram188_run16 : Option (Grid 11) := box36647_4_gram188_run16Rows.map Grid.ofRows
private theorem box36647_4_gram188_run16_eq : (box36647_4_gram188_run8.bind (run row36647Orientation.signs 8 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230321092869186986486a1405150218230312032102165619463849164816461523120918682a5216586a461948164a461)) = box36647_4_gram188_run16 := by decide +kernel

private def box36647_4_gram188_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram188_run16.bind (run row36647Orientation.signs 8 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230321092869186986486a140515021823031203210216561946384916481646152))).map Grid.toRows)
private def box36647_4_gram188_run24 : Option (Grid 11) := box36647_4_gram188_run24Rows.map Grid.ofRows
private theorem box36647_4_gram188_run24_eq : (box36647_4_gram188_run16.bind (run row36647Orientation.signs 8 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230321092869186986486a140515021823031203210216561946384916481646152)) = box36647_4_gram188_run24 := by decide +kernel

private def box36647_4_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram188_run24.bind (run row36647Orientation.signs 8 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230321092869186986486a1405150218230))).map Grid.toRows)
private def box36647_4_gram188_run32 : Option (Grid 11) := box36647_4_gram188_run32Rows.map Grid.ofRows
private theorem box36647_4_gram188_run32_eq : (box36647_4_gram188_run24.bind (run row36647Orientation.signs 8 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230321092869186986486a1405150218230)) = box36647_4_gram188_run32 := by decide +kernel

private def box36647_4_gram188_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram188_run32.bind (run row36647Orientation.signs 8 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230))).map Grid.toRows)
private def box36647_4_gram188_run40 : Option (Grid 11) := box36647_4_gram188_run40Rows.map Grid.ofRows
private theorem box36647_4_gram188_run40_eq : (box36647_4_gram188_run32.bind (run row36647Orientation.signs 8 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230)) = box36647_4_gram188_run40 := by decide +kernel

private def box36647_4_gram188_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram188_run40.bind (run row36647Orientation.signs 8 0x607370637692709263a1a38190416041312032989286406582738792937250626052))).map Grid.toRows)
private def box36647_4_gram188_run48 : Option (Grid 11) := box36647_4_gram188_run48Rows.map Grid.ofRows
private theorem box36647_4_gram188_run48_eq : (box36647_4_gram188_run40.bind (run row36647Orientation.signs 8 0x607370637692709263a1a38190416041312032989286406582738792937250626052)) = box36647_4_gram188_run48 := by decide +kernel

private def box36647_4_gram188_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram188_run48.bind (run row36647Orientation.signs 8 0x607370637692709263a1a381904160413120))).map Grid.toRows)
private def box36647_4_gram188_run56 : Option (Grid 11) := box36647_4_gram188_run56Rows.map Grid.ofRows
private theorem box36647_4_gram188_run56_eq : (box36647_4_gram188_run48.bind (run row36647Orientation.signs 8 0x607370637692709263a1a381904160413120)) = box36647_4_gram188_run56 := by decide +kernel

private def box36647_4_gram188_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram188_run56.bind (run row36647Orientation.signs 1 0x6073))).map Grid.toRows)
private def box36647_4_gram188_run64 : Option (Grid 11) := box36647_4_gram188_run64Rows.map Grid.ofRows
private theorem box36647_4_gram188_run64_eq : (box36647_4_gram188_run56.bind (run row36647Orientation.signs 1 0x6073)) = box36647_4_gram188_run64 := by decide +kernel

private theorem box36647_4_gram188_run : box36647_4_gram182_right.bind (run row36647Orientation.signs 65 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230321092869186986486a1405150218230312032102165619463849164816461523120918682a5216586a461948164a46191a686a4a964986485646152a46121a686a461949154615221a6a46561949564) = box36647_4_gram188_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230321092869186986486a1405150218230312032102165619463849164816461523120918682a5216586a461948164a46191a686a4a964986485646152a46121a686a461949154615221a6a46561949564 box36647_4_gram188_run0_eq (run_from_eq row36647Orientation.signs 8 49 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230321092869186986486a1405150218230312032102165619463849164816461523120918682a5216586a461948164a46191a686a4a964986485646152a46121a6 box36647_4_gram188_run8_eq (run_from_eq row36647Orientation.signs 8 41 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230321092869186986486a1405150218230312032102165619463849164816461523120918682a5216586a461948164a461 box36647_4_gram188_run16_eq (run_from_eq row36647Orientation.signs 8 33 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230321092869186986486a140515021823031203210216561946384916481646152 box36647_4_gram188_run24_eq (run_from_eq row36647Orientation.signs 8 25 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230321092869186986486a1405150218230 box36647_4_gram188_run32_eq (run_from_eq row36647Orientation.signs 8 17 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230 box36647_4_gram188_run40_eq (run_from_eq row36647Orientation.signs 8 9 0x607370637692709263a1a38190416041312032989286406582738792937250626052 box36647_4_gram188_run48_eq (run_from_eq row36647Orientation.signs 8 1 0x607370637692709263a1a381904160413120 box36647_4_gram188_run56_eq (box36647_4_gram188_run64_eq))))))))

def box36647_4_gram188 : Tree 11 := .close 65 0x607370637692709263a1a381904160413120329892864065827387929372506260525061609882a692868273879290418230321092869186986486a1405150218230312032102165619463849164816461523120918682a5216586a461948164a46191a686a4a964986485646152a46121a686a461949154615221a6a46561949564
private theorem box36647_4_gram188_checked : box36647_4_gram188.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram182_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram188_run (by decide +kernel)

def box36647_4_gram182 : Tree 11 := .split 7 0x615221a64265615242a621a5a265 4 6 (-119471492268052) box36647_4_gram183 box36647_4_gram188
private theorem box36647_4_gram182_checked : box36647_4_gram182.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram181_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram182_run box36647_4_gram182_left_eq box36647_4_gram182_right_eq box36647_4_gram183_checked box36647_4_gram188_checked

private def box36647_4_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram181_right.bind (run row36647Orientation.signs 2 0x92767652))).map Grid.toRows)
private def box36647_4_gram189_run0 : Option (Grid 11) := box36647_4_gram189_run0Rows.map Grid.ofRows
private theorem box36647_4_gram189_run0_eq : (box36647_4_gram181_right.bind (run row36647Orientation.signs 2 0x92767652)) = box36647_4_gram189_run0 := by decide +kernel

private theorem box36647_4_gram189_run : box36647_4_gram181_right.bind (run row36647Orientation.signs 2 0x92767652) = box36647_4_gram189_run0 :=
  box36647_4_gram189_run0_eq

private def box36647_4_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram189_run0 0 0 4 6 (-119471492268052) false).map Grid.toRows)
private def box36647_4_gram189_left : Option (Grid 11) := box36647_4_gram189_leftRows.map Grid.ofRows
private theorem box36647_4_gram189_left_eq : splitChild? row36647Orientation.signs box36647_4_gram189_run0 0 0 4 6 (-119471492268052) false = box36647_4_gram189_left := by decide +kernel

private def box36647_4_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram189_run0 0 0 4 6 (-119471492268052) true).map Grid.toRows)
private def box36647_4_gram189_right : Option (Grid 11) := box36647_4_gram189_rightRows.map Grid.ofRows
private theorem box36647_4_gram189_right_eq : splitChild? row36647Orientation.signs box36647_4_gram189_run0 0 0 4 6 (-119471492268052) true = box36647_4_gram189_right := by decide +kernel

private theorem box36647_4_gram190_run : box36647_4_gram189_left.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram189_left :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram189_left

private def box36647_4_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram189_left 0 0 5 6 (170735203596235) false).map Grid.toRows)
private def box36647_4_gram190_left : Option (Grid 11) := box36647_4_gram190_leftRows.map Grid.ofRows
private theorem box36647_4_gram190_left_eq : splitChild? row36647Orientation.signs box36647_4_gram189_left 0 0 5 6 (170735203596235) false = box36647_4_gram190_left := by decide +kernel

private def box36647_4_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram189_left 0 0 5 6 (170735203596235) true).map Grid.toRows)
private def box36647_4_gram190_right : Option (Grid 11) := box36647_4_gram190_rightRows.map Grid.ofRows
private theorem box36647_4_gram190_right_eq : splitChild? row36647Orientation.signs box36647_4_gram189_left 0 0 5 6 (170735203596235) true = box36647_4_gram190_right := by decide +kernel

private def box36647_4_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram190_left.bind (run row36647Orientation.signs 5 0x4265615242a621a5a265))).map Grid.toRows)
private def box36647_4_gram191_run0 : Option (Grid 11) := box36647_4_gram191_run0Rows.map Grid.ofRows
private theorem box36647_4_gram191_run0_eq : (box36647_4_gram190_left.bind (run row36647Orientation.signs 5 0x4265615242a621a5a265)) = box36647_4_gram191_run0 := by decide +kernel

private theorem box36647_4_gram191_run : box36647_4_gram190_left.bind (run row36647Orientation.signs 5 0x4265615242a621a5a265) = box36647_4_gram191_run0 :=
  box36647_4_gram191_run0_eq

private def box36647_4_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram191_run0 0 0 4 5 (16944069611682) false).map Grid.toRows)
private def box36647_4_gram191_left : Option (Grid 11) := box36647_4_gram191_leftRows.map Grid.ofRows
private theorem box36647_4_gram191_left_eq : splitChild? row36647Orientation.signs box36647_4_gram191_run0 0 0 4 5 (16944069611682) false = box36647_4_gram191_left := by decide +kernel

private def box36647_4_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram191_run0 0 0 4 5 (16944069611682) true).map Grid.toRows)
private def box36647_4_gram191_right : Option (Grid 11) := box36647_4_gram191_rightRows.map Grid.ofRows
private theorem box36647_4_gram191_right_eq : splitChild? row36647Orientation.signs box36647_4_gram191_run0 0 0 4 5 (16944069611682) true = box36647_4_gram191_right := by decide +kernel

private def box36647_4_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram191_left.bind (run row36647Orientation.signs 8 0x506260525061506261522165619491649154615221a64265619495649154))).map Grid.toRows)
private def box36647_4_gram192_run0 : Option (Grid 11) := box36647_4_gram192_run0Rows.map Grid.ofRows
private theorem box36647_4_gram192_run0_eq : (box36647_4_gram191_left.bind (run row36647Orientation.signs 8 0x506260525061506261522165619491649154615221a64265619495649154)) = box36647_4_gram192_run0 := by decide +kernel

private def box36647_4_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram192_run0.bind (run row36647Orientation.signs 7 0x5062605250615062615221656194))).map Grid.toRows)
private def box36647_4_gram192_run8 : Option (Grid 11) := box36647_4_gram192_run8Rows.map Grid.ofRows
private theorem box36647_4_gram192_run8_eq : (box36647_4_gram192_run0.bind (run row36647Orientation.signs 7 0x5062605250615062615221656194)) = box36647_4_gram192_run8 := by decide +kernel

private theorem box36647_4_gram192_run : box36647_4_gram191_left.bind (run row36647Orientation.signs 15 0x506260525061506261522165619491649154615221a64265619495649154) = box36647_4_gram192_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x506260525061506261522165619491649154615221a64265619495649154 box36647_4_gram192_run0_eq (box36647_4_gram192_run8_eq)

private def box36647_4_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram192_run8 0 0 4 5 (4128141779636) false).map Grid.toRows)
private def box36647_4_gram192_left : Option (Grid 11) := box36647_4_gram192_leftRows.map Grid.ofRows
private theorem box36647_4_gram192_left_eq : splitChild? row36647Orientation.signs box36647_4_gram192_run8 0 0 4 5 (4128141779636) false = box36647_4_gram192_left := by decide +kernel

private def box36647_4_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram192_run8 0 0 4 5 (4128141779636) true).map Grid.toRows)
private def box36647_4_gram192_right : Option (Grid 11) := box36647_4_gram192_rightRows.map Grid.ofRows
private theorem box36647_4_gram192_right_eq : splitChild? row36647Orientation.signs box36647_4_gram192_run8 0 0 4 5 (4128141779636) true = box36647_4_gram192_right := by decide +kernel

private def box36647_4_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram192_left.bind (run row36647Orientation.signs 7 0x6542421040525042425140515041))).map Grid.toRows)
private def box36647_4_gram193_run0 : Option (Grid 11) := box36647_4_gram193_run0Rows.map Grid.ofRows
private theorem box36647_4_gram193_run0_eq : (box36647_4_gram192_left.bind (run row36647Orientation.signs 7 0x6542421040525042425140515041)) = box36647_4_gram193_run0 := by decide +kernel

private theorem box36647_4_gram193_run : box36647_4_gram192_left.bind (run row36647Orientation.signs 7 0x6542421040525042425140515041) = box36647_4_gram193_run0 :=
  box36647_4_gram193_run0_eq

def box36647_4_gram193 : Tree 11 := .close 7 0x6542421040525042425140515041
private theorem box36647_4_gram193_checked : box36647_4_gram193.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram192_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram193_run (by decide +kernel)

private def box36647_4_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram192_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_4_gram194_run0 : Option (Grid 11) := box36647_4_gram194_run0Rows.map Grid.ofRows
private theorem box36647_4_gram194_run0_eq : (box36647_4_gram192_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_4_gram194_run0 := by decide +kernel

private theorem box36647_4_gram194_run : box36647_4_gram192_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_4_gram194_run0 :=
  box36647_4_gram194_run0_eq

def box36647_4_gram194 : Tree 11 := .close 2 0x65424251
private theorem box36647_4_gram194_checked : box36647_4_gram194.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram192_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram194_run (by decide +kernel)

def box36647_4_gram192 : Tree 11 := .split 15 0x506260525061506261522165619491649154615221a64265619495649154 4 5 (4128141779636) box36647_4_gram193 box36647_4_gram194
private theorem box36647_4_gram192_checked : box36647_4_gram192.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram191_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram192_run box36647_4_gram192_left_eq box36647_4_gram192_right_eq box36647_4_gram193_checked box36647_4_gram194_checked

private def box36647_4_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram191_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_4_gram195_run0 : Option (Grid 11) := box36647_4_gram195_run0Rows.map Grid.ofRows
private theorem box36647_4_gram195_run0_eq : (box36647_4_gram191_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_4_gram195_run0 := by decide +kernel

private theorem box36647_4_gram195_run : box36647_4_gram191_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_4_gram195_run0 :=
  box36647_4_gram195_run0_eq

def box36647_4_gram195 : Tree 11 := .close 2 0x65424251
private theorem box36647_4_gram195_checked : box36647_4_gram195.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram191_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram195_run (by decide +kernel)

def box36647_4_gram191 : Tree 11 := .split 5 0x4265615242a621a5a265 4 5 (16944069611682) box36647_4_gram192 box36647_4_gram195
private theorem box36647_4_gram191_checked : box36647_4_gram191.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram190_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram191_run box36647_4_gram191_left_eq box36647_4_gram191_right_eq box36647_4_gram192_checked box36647_4_gram195_checked

private def box36647_4_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram190_right.bind (run row36647Orientation.signs 5 0x429676a5a75221a5a265))).map Grid.toRows)
private def box36647_4_gram196_run0 : Option (Grid 11) := box36647_4_gram196_run0Rows.map Grid.ofRows
private theorem box36647_4_gram196_run0_eq : (box36647_4_gram190_right.bind (run row36647Orientation.signs 5 0x429676a5a75221a5a265)) = box36647_4_gram196_run0 := by decide +kernel

private theorem box36647_4_gram196_run : box36647_4_gram190_right.bind (run row36647Orientation.signs 5 0x429676a5a75221a5a265) = box36647_4_gram196_run0 :=
  box36647_4_gram196_run0_eq

private def box36647_4_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram196_run0 0 0 4 5 (16944069611682) false).map Grid.toRows)
private def box36647_4_gram196_left : Option (Grid 11) := box36647_4_gram196_leftRows.map Grid.ofRows
private theorem box36647_4_gram196_left_eq : splitChild? row36647Orientation.signs box36647_4_gram196_run0 0 0 4 5 (16944069611682) false = box36647_4_gram196_left := by decide +kernel

private def box36647_4_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram196_run0 0 0 4 5 (16944069611682) true).map Grid.toRows)
private def box36647_4_gram196_right : Option (Grid 11) := box36647_4_gram196_rightRows.map Grid.ofRows
private theorem box36647_4_gram196_right_eq : splitChild? row36647Orientation.signs box36647_4_gram196_run0 0 0 4 5 (16944069611682) true = box36647_4_gram196_right := by decide +kernel

private def box36647_4_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram196_left.bind (run row36647Orientation.signs 3 0x506242515041))).map Grid.toRows)
private def box36647_4_gram197_run0 : Option (Grid 11) := box36647_4_gram197_run0Rows.map Grid.ofRows
private theorem box36647_4_gram197_run0_eq : (box36647_4_gram196_left.bind (run row36647Orientation.signs 3 0x506242515041)) = box36647_4_gram197_run0 := by decide +kernel

private theorem box36647_4_gram197_run : box36647_4_gram196_left.bind (run row36647Orientation.signs 3 0x506242515041) = box36647_4_gram197_run0 :=
  box36647_4_gram197_run0_eq

private def box36647_4_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram197_run0 0 0 5 6 (183551131428281) false).map Grid.toRows)
private def box36647_4_gram197_left : Option (Grid 11) := box36647_4_gram197_leftRows.map Grid.ofRows
private theorem box36647_4_gram197_left_eq : splitChild? row36647Orientation.signs box36647_4_gram197_run0 0 0 5 6 (183551131428281) false = box36647_4_gram197_left := by decide +kernel

private def box36647_4_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram197_run0 0 0 5 6 (183551131428281) true).map Grid.toRows)
private def box36647_4_gram197_right : Option (Grid 11) := box36647_4_gram197_rightRows.map Grid.ofRows
private theorem box36647_4_gram197_right_eq : splitChild? row36647Orientation.signs box36647_4_gram197_run0 0 0 5 6 (183551131428281) true = box36647_4_gram197_right := by decide +kernel

private def box36647_4_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram197_left.bind (run row36647Orientation.signs 8 0x91649154615454626152654242109564402121505042405150424051426550626052))).map Grid.toRows)
private def box36647_4_gram198_run0 : Option (Grid 11) := box36647_4_gram198_run0Rows.map Grid.ofRows
private theorem box36647_4_gram198_run0_eq : (box36647_4_gram197_left.bind (run row36647Orientation.signs 8 0x91649154615454626152654242109564402121505042405150424051426550626052)) = box36647_4_gram198_run0 := by decide +kernel

private def box36647_4_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram198_run0.bind (run row36647Orientation.signs 8 0x916491546154546261526542421095644021))).map Grid.toRows)
private def box36647_4_gram198_run8 : Option (Grid 11) := box36647_4_gram198_run8Rows.map Grid.ofRows
private theorem box36647_4_gram198_run8_eq : (box36647_4_gram198_run0.bind (run row36647Orientation.signs 8 0x916491546154546261526542421095644021)) = box36647_4_gram198_run8 := by decide +kernel

private def box36647_4_gram198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram198_run8.bind (run row36647Orientation.signs 1 0x9164))).map Grid.toRows)
private def box36647_4_gram198_run16 : Option (Grid 11) := box36647_4_gram198_run16Rows.map Grid.ofRows
private theorem box36647_4_gram198_run16_eq : (box36647_4_gram198_run8.bind (run row36647Orientation.signs 1 0x9164)) = box36647_4_gram198_run16 := by decide +kernel

private theorem box36647_4_gram198_run : box36647_4_gram197_left.bind (run row36647Orientation.signs 17 0x91649154615454626152654242109564402121505042405150424051426550626052) = box36647_4_gram198_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x91649154615454626152654242109564402121505042405150424051426550626052 box36647_4_gram198_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x916491546154546261526542421095644021 box36647_4_gram198_run8_eq (box36647_4_gram198_run16_eq))

def box36647_4_gram198 : Tree 11 := .close 17 0x91649154615454626152654242109564402121505042405150424051426550626052
private theorem box36647_4_gram198_checked : box36647_4_gram198.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram197_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram198_run (by decide +kernel)

private def box36647_4_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram197_right.bind (run row36647Orientation.signs 8 0xa210a065a083a34243a8a361a321312042103210809686a461946384986491549054637261526052402121503210a46586a495646452504221503120421050424021215042105042405142105042405176a521a5a17571a2a7525042405143a8a765a465a2654265a06250626052))).map Grid.toRows)
private def box36647_4_gram199_run0 : Option (Grid 11) := box36647_4_gram199_run0Rows.map Grid.ofRows
private theorem box36647_4_gram199_run0_eq : (box36647_4_gram197_right.bind (run row36647Orientation.signs 8 0xa210a065a083a34243a8a361a321312042103210809686a461946384986491549054637261526052402121503210a46586a495646452504221503120421050424021215042105042405142105042405176a521a5a17571a2a7525042405143a8a765a465a2654265a06250626052)) = box36647_4_gram199_run0 := by decide +kernel

private def box36647_4_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram199_run0.bind (run row36647Orientation.signs 8 0xa210a065a083a34243a8a361a321312042103210809686a461946384986491549054637261526052402121503210a46586a495646452504221503120421050424021215042105042405142105042405176a521a5a17571a2a75250424051))).map Grid.toRows)
private def box36647_4_gram199_run8 : Option (Grid 11) := box36647_4_gram199_run8Rows.map Grid.ofRows
private theorem box36647_4_gram199_run8_eq : (box36647_4_gram199_run0.bind (run row36647Orientation.signs 8 0xa210a065a083a34243a8a361a321312042103210809686a461946384986491549054637261526052402121503210a46586a495646452504221503120421050424021215042105042405142105042405176a521a5a17571a2a75250424051)) = box36647_4_gram199_run8 := by decide +kernel

private def box36647_4_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram199_run8.bind (run row36647Orientation.signs 8 0xa210a065a083a34243a8a361a321312042103210809686a461946384986491549054637261526052402121503210a46586a495646452504221503120421050424021215042105042405142105042))).map Grid.toRows)
private def box36647_4_gram199_run16 : Option (Grid 11) := box36647_4_gram199_run16Rows.map Grid.ofRows
private theorem box36647_4_gram199_run16_eq : (box36647_4_gram199_run8.bind (run row36647Orientation.signs 8 0xa210a065a083a34243a8a361a321312042103210809686a461946384986491549054637261526052402121503210a46586a495646452504221503120421050424021215042105042405142105042)) = box36647_4_gram199_run16 := by decide +kernel

private def box36647_4_gram199_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram199_run16.bind (run row36647Orientation.signs 8 0xa210a065a083a34243a8a361a321312042103210809686a461946384986491549054637261526052402121503210a46586a4956464525042215031204210))).map Grid.toRows)
private def box36647_4_gram199_run24 : Option (Grid 11) := box36647_4_gram199_run24Rows.map Grid.ofRows
private theorem box36647_4_gram199_run24_eq : (box36647_4_gram199_run16.bind (run row36647Orientation.signs 8 0xa210a065a083a34243a8a361a321312042103210809686a461946384986491549054637261526052402121503210a46586a4956464525042215031204210)) = box36647_4_gram199_run24 := by decide +kernel

private def box36647_4_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram199_run24.bind (run row36647Orientation.signs 8 0xa210a065a083a34243a8a361a321312042103210809686a461946384986491549054637261526052402121503210))).map Grid.toRows)
private def box36647_4_gram199_run32 : Option (Grid 11) := box36647_4_gram199_run32Rows.map Grid.ofRows
private theorem box36647_4_gram199_run32_eq : (box36647_4_gram199_run24.bind (run row36647Orientation.signs 8 0xa210a065a083a34243a8a361a321312042103210809686a461946384986491549054637261526052402121503210)) = box36647_4_gram199_run32 := by decide +kernel

private def box36647_4_gram199_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram199_run32.bind (run row36647Orientation.signs 8 0xa210a065a083a34243a8a361a321312042103210809686a4619463849864))).map Grid.toRows)
private def box36647_4_gram199_run40 : Option (Grid 11) := box36647_4_gram199_run40Rows.map Grid.ofRows
private theorem box36647_4_gram199_run40_eq : (box36647_4_gram199_run32.bind (run row36647Orientation.signs 8 0xa210a065a083a34243a8a361a321312042103210809686a4619463849864)) = box36647_4_gram199_run40 := by decide +kernel

private def box36647_4_gram199_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram199_run40.bind (run row36647Orientation.signs 7 0xa210a065a083a34243a8a361a321))).map Grid.toRows)
private def box36647_4_gram199_run48 : Option (Grid 11) := box36647_4_gram199_run48Rows.map Grid.ofRows
private theorem box36647_4_gram199_run48_eq : (box36647_4_gram199_run40.bind (run row36647Orientation.signs 7 0xa210a065a083a34243a8a361a321)) = box36647_4_gram199_run48 := by decide +kernel

private theorem box36647_4_gram199_run : box36647_4_gram197_right.bind (run row36647Orientation.signs 55 0xa210a065a083a34243a8a361a321312042103210809686a461946384986491549054637261526052402121503210a46586a495646452504221503120421050424021215042105042405142105042405176a521a5a17571a2a7525042405143a8a765a465a2654265a06250626052) = box36647_4_gram199_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0xa210a065a083a34243a8a361a321312042103210809686a461946384986491549054637261526052402121503210a46586a495646452504221503120421050424021215042105042405142105042405176a521a5a17571a2a7525042405143a8a765a465a2654265a06250626052 box36647_4_gram199_run0_eq (run_from_eq row36647Orientation.signs 8 39 0xa210a065a083a34243a8a361a321312042103210809686a461946384986491549054637261526052402121503210a46586a495646452504221503120421050424021215042105042405142105042405176a521a5a17571a2a75250424051 box36647_4_gram199_run8_eq (run_from_eq row36647Orientation.signs 8 31 0xa210a065a083a34243a8a361a321312042103210809686a461946384986491549054637261526052402121503210a46586a495646452504221503120421050424021215042105042405142105042 box36647_4_gram199_run16_eq (run_from_eq row36647Orientation.signs 8 23 0xa210a065a083a34243a8a361a321312042103210809686a461946384986491549054637261526052402121503210a46586a4956464525042215031204210 box36647_4_gram199_run24_eq (run_from_eq row36647Orientation.signs 8 15 0xa210a065a083a34243a8a361a321312042103210809686a461946384986491549054637261526052402121503210 box36647_4_gram199_run32_eq (run_from_eq row36647Orientation.signs 8 7 0xa210a065a083a34243a8a361a321312042103210809686a4619463849864 box36647_4_gram199_run40_eq (box36647_4_gram199_run48_eq))))))

def box36647_4_gram199 : Tree 11 := .close 55 0xa210a065a083a34243a8a361a321312042103210809686a461946384986491549054637261526052402121503210a46586a495646452504221503120421050424021215042105042405142105042405176a521a5a17571a2a7525042405143a8a765a465a2654265a06250626052
private theorem box36647_4_gram199_checked : box36647_4_gram199.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram197_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram199_run (by decide +kernel)

def box36647_4_gram197 : Tree 11 := .split 3 0x506242515041 5 6 (183551131428281) box36647_4_gram198 box36647_4_gram199
private theorem box36647_4_gram197_checked : box36647_4_gram197.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram196_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram197_run box36647_4_gram197_left_eq box36647_4_gram197_right_eq box36647_4_gram198_checked box36647_4_gram199_checked

private def box36647_4_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram196_right.bind (run row36647Orientation.signs 8 0x625454626452654242512176426561949154615242979276956474624251))).map Grid.toRows)
private def box36647_4_gram200_run0 : Option (Grid 11) := box36647_4_gram200_run0Rows.map Grid.ofRows
private theorem box36647_4_gram200_run0_eq : (box36647_4_gram196_right.bind (run row36647Orientation.signs 8 0x625454626452654242512176426561949154615242979276956474624251)) = box36647_4_gram200_run0 := by decide +kernel

private def box36647_4_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram200_run0.bind (run row36647Orientation.signs 7 0x6254546264526542425121764265))).map Grid.toRows)
private def box36647_4_gram200_run8 : Option (Grid 11) := box36647_4_gram200_run8Rows.map Grid.ofRows
private theorem box36647_4_gram200_run8_eq : (box36647_4_gram200_run0.bind (run row36647Orientation.signs 7 0x6254546264526542425121764265)) = box36647_4_gram200_run8 := by decide +kernel

private theorem box36647_4_gram200_run : box36647_4_gram196_right.bind (run row36647Orientation.signs 15 0x625454626452654242512176426561949154615242979276956474624251) = box36647_4_gram200_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x625454626452654242512176426561949154615242979276956474624251 box36647_4_gram200_run0_eq (box36647_4_gram200_run8_eq)

def box36647_4_gram200 : Tree 11 := .close 15 0x625454626452654242512176426561949154615242979276956474624251
private theorem box36647_4_gram200_checked : box36647_4_gram200.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram196_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram200_run (by decide +kernel)

def box36647_4_gram196 : Tree 11 := .split 5 0x429676a5a75221a5a265 4 5 (16944069611682) box36647_4_gram197 box36647_4_gram200
private theorem box36647_4_gram196_checked : box36647_4_gram196.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram190_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram196_run box36647_4_gram196_left_eq box36647_4_gram196_right_eq box36647_4_gram197_checked box36647_4_gram200_checked

def box36647_4_gram190 : Tree 11 := .split 0 0x0 5 6 (170735203596235) box36647_4_gram191 box36647_4_gram196
private theorem box36647_4_gram190_checked : box36647_4_gram190.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram189_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram190_run box36647_4_gram190_left_eq box36647_4_gram190_right_eq box36647_4_gram191_checked box36647_4_gram196_checked

private def box36647_4_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram189_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_4_gram201_run0 : Option (Grid 11) := box36647_4_gram201_run0Rows.map Grid.ofRows
private theorem box36647_4_gram201_run0_eq : (box36647_4_gram189_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_4_gram201_run0 := by decide +kernel

private theorem box36647_4_gram201_run : box36647_4_gram189_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_4_gram201_run0 :=
  box36647_4_gram201_run0_eq

private def box36647_4_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram201_run0 0 0 5 6 (170735203596235) false).map Grid.toRows)
private def box36647_4_gram201_left : Option (Grid 11) := box36647_4_gram201_leftRows.map Grid.ofRows
private theorem box36647_4_gram201_left_eq : splitChild? row36647Orientation.signs box36647_4_gram201_run0 0 0 5 6 (170735203596235) false = box36647_4_gram201_left := by decide +kernel

private def box36647_4_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram201_run0 0 0 5 6 (170735203596235) true).map Grid.toRows)
private def box36647_4_gram201_right : Option (Grid 11) := box36647_4_gram201_rightRows.map Grid.ofRows
private theorem box36647_4_gram201_right_eq : splitChild? row36647Orientation.signs box36647_4_gram201_run0 0 0 5 6 (170735203596235) true = box36647_4_gram201_right := by decide +kernel

private def box36647_4_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram201_left.bind (run row36647Orientation.signs 1 0x4265))).map Grid.toRows)
private def box36647_4_gram202_run0 : Option (Grid 11) := box36647_4_gram202_run0Rows.map Grid.ofRows
private theorem box36647_4_gram202_run0_eq : (box36647_4_gram201_left.bind (run row36647Orientation.signs 1 0x4265)) = box36647_4_gram202_run0 := by decide +kernel

private theorem box36647_4_gram202_run : box36647_4_gram201_left.bind (run row36647Orientation.signs 1 0x4265) = box36647_4_gram202_run0 :=
  box36647_4_gram202_run0_eq

private def box36647_4_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram202_run0 0 0 4 5 (16944069611682) false).map Grid.toRows)
private def box36647_4_gram202_left : Option (Grid 11) := box36647_4_gram202_leftRows.map Grid.ofRows
private theorem box36647_4_gram202_left_eq : splitChild? row36647Orientation.signs box36647_4_gram202_run0 0 0 4 5 (16944069611682) false = box36647_4_gram202_left := by decide +kernel

private def box36647_4_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram202_run0 0 0 4 5 (16944069611682) true).map Grid.toRows)
private def box36647_4_gram202_right : Option (Grid 11) := box36647_4_gram202_rightRows.map Grid.ofRows
private theorem box36647_4_gram202_right_eq : splitChild? row36647Orientation.signs box36647_4_gram202_run0 0 0 4 5 (16944069611682) true = box36647_4_gram202_right := by decide +kernel

private def box36647_4_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram202_left.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_4_gram203_run0 : Option (Grid 11) := box36647_4_gram203_run0Rows.map Grid.ofRows
private theorem box36647_4_gram203_run0_eq : (box36647_4_gram202_left.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_4_gram203_run0 := by decide +kernel

private theorem box36647_4_gram203_run : box36647_4_gram202_left.bind (run row36647Orientation.signs 2 0x65424251) = box36647_4_gram203_run0 :=
  box36647_4_gram203_run0_eq

def box36647_4_gram203 : Tree 11 := .close 2 0x65424251
private theorem box36647_4_gram203_checked : box36647_4_gram203.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram202_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram203_run (by decide +kernel)

private def box36647_4_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram202_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_4_gram204_run0 : Option (Grid 11) := box36647_4_gram204_run0Rows.map Grid.ofRows
private theorem box36647_4_gram204_run0_eq : (box36647_4_gram202_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_4_gram204_run0 := by decide +kernel

private theorem box36647_4_gram204_run : box36647_4_gram202_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_4_gram204_run0 :=
  box36647_4_gram204_run0_eq

def box36647_4_gram204 : Tree 11 := .close 2 0x65424251
private theorem box36647_4_gram204_checked : box36647_4_gram204.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram202_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram204_run (by decide +kernel)

def box36647_4_gram202 : Tree 11 := .split 1 0x4265 4 5 (16944069611682) box36647_4_gram203 box36647_4_gram204
private theorem box36647_4_gram202_checked : box36647_4_gram202.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram201_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram202_run box36647_4_gram202_left_eq box36647_4_gram202_right_eq box36647_4_gram203_checked box36647_4_gram204_checked

private def box36647_4_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram201_right.bind (run row36647Orientation.signs 7 0x4265427621a57495a26595647652))).map Grid.toRows)
private def box36647_4_gram205_run0 : Option (Grid 11) := box36647_4_gram205_run0Rows.map Grid.ofRows
private theorem box36647_4_gram205_run0_eq : (box36647_4_gram201_right.bind (run row36647Orientation.signs 7 0x4265427621a57495a26595647652)) = box36647_4_gram205_run0 := by decide +kernel

private theorem box36647_4_gram205_run : box36647_4_gram201_right.bind (run row36647Orientation.signs 7 0x4265427621a57495a26595647652) = box36647_4_gram205_run0 :=
  box36647_4_gram205_run0_eq

private def box36647_4_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram205_run0 0 0 4 5 (16944069611682) false).map Grid.toRows)
private def box36647_4_gram205_left : Option (Grid 11) := box36647_4_gram205_leftRows.map Grid.ofRows
private theorem box36647_4_gram205_left_eq : splitChild? row36647Orientation.signs box36647_4_gram205_run0 0 0 4 5 (16944069611682) false = box36647_4_gram205_left := by decide +kernel

private def box36647_4_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram205_run0 0 0 4 5 (16944069611682) true).map Grid.toRows)
private def box36647_4_gram205_right : Option (Grid 11) := box36647_4_gram205_rightRows.map Grid.ofRows
private theorem box36647_4_gram205_right_eq : splitChild? row36647Orientation.signs box36647_4_gram205_run0 0 0 4 5 (16944069611682) true = box36647_4_gram205_right := by decide +kernel

private def box36647_4_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram205_left.bind (run row36647Orientation.signs 4 0x6542425154624251))).map Grid.toRows)
private def box36647_4_gram206_run0 : Option (Grid 11) := box36647_4_gram206_run0Rows.map Grid.ofRows
private theorem box36647_4_gram206_run0_eq : (box36647_4_gram205_left.bind (run row36647Orientation.signs 4 0x6542425154624251)) = box36647_4_gram206_run0 := by decide +kernel

private theorem box36647_4_gram206_run : box36647_4_gram205_left.bind (run row36647Orientation.signs 4 0x6542425154624251) = box36647_4_gram206_run0 :=
  box36647_4_gram206_run0_eq

def box36647_4_gram206 : Tree 11 := .close 4 0x6542425154624251
private theorem box36647_4_gram206_checked : box36647_4_gram206.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram205_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram206_run (by decide +kernel)

private def box36647_4_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram205_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_4_gram207_run0 : Option (Grid 11) := box36647_4_gram207_run0Rows.map Grid.ofRows
private theorem box36647_4_gram207_run0_eq : (box36647_4_gram205_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_4_gram207_run0 := by decide +kernel

private theorem box36647_4_gram207_run : box36647_4_gram205_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_4_gram207_run0 :=
  box36647_4_gram207_run0_eq

def box36647_4_gram207 : Tree 11 := .close 2 0x65424251
private theorem box36647_4_gram207_checked : box36647_4_gram207.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram205_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram207_run (by decide +kernel)

def box36647_4_gram205 : Tree 11 := .split 7 0x4265427621a57495a26595647652 4 5 (16944069611682) box36647_4_gram206 box36647_4_gram207
private theorem box36647_4_gram205_checked : box36647_4_gram205.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram201_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram205_run box36647_4_gram205_left_eq box36647_4_gram205_right_eq box36647_4_gram206_checked box36647_4_gram207_checked

def box36647_4_gram201 : Tree 11 := .split 1 0x4296 5 6 (170735203596235) box36647_4_gram202 box36647_4_gram205
private theorem box36647_4_gram201_checked : box36647_4_gram201.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram189_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram201_run box36647_4_gram201_left_eq box36647_4_gram201_right_eq box36647_4_gram202_checked box36647_4_gram205_checked

def box36647_4_gram189 : Tree 11 := .split 2 0x92767652 4 6 (-119471492268052) box36647_4_gram190 box36647_4_gram201
private theorem box36647_4_gram189_checked : box36647_4_gram189.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram181_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram189_run box36647_4_gram189_left_eq box36647_4_gram189_right_eq box36647_4_gram190_checked box36647_4_gram201_checked

def box36647_4_gram181 : Tree 11 := .split 1 0x6194 5 6 (145103347932143) box36647_4_gram182 box36647_4_gram189
theorem box36647_4_gram181_checked : box36647_4_gram181.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram83_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram181_run box36647_4_gram181_left_eq box36647_4_gram181_right_eq box36647_4_gram182_checked box36647_4_gram189_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
