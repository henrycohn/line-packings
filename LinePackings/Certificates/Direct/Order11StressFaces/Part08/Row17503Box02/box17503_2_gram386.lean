module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_2_gram386_run : box17503_2_gram385_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram385_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram385_left

private def box17503_2_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram385_left 0 0 1 10 (118038431887946) false).map Grid.toRows)
private def box17503_2_gram386_left : Option (Grid 11) := box17503_2_gram386_leftRows.map Grid.ofRows
private theorem box17503_2_gram386_left_eq : splitChild? row17503Orientation.signs box17503_2_gram385_left 0 0 1 10 (118038431887946) false = box17503_2_gram386_left := by decide +kernel

private def box17503_2_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram385_left 0 0 1 10 (118038431887946) true).map Grid.toRows)
private def box17503_2_gram386_right : Option (Grid 11) := box17503_2_gram386_rightRows.map Grid.ofRows
private theorem box17503_2_gram386_right_eq : splitChild? row17503Orientation.signs box17503_2_gram385_left 0 0 1 10 (118038431887946) true = box17503_2_gram386_right := by decide +kernel

private def box17503_2_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram386_left.bind (run row17503Orientation.signs 2 0x84a1a371))).map Grid.toRows)
private def box17503_2_gram387_run0 : Option (Grid 11) := box17503_2_gram387_run0Rows.map Grid.ofRows
private theorem box17503_2_gram387_run0_eq : (box17503_2_gram386_left.bind (run row17503Orientation.signs 2 0x84a1a371)) = box17503_2_gram387_run0 := by decide +kernel

private theorem box17503_2_gram387_run : box17503_2_gram386_left.bind (run row17503Orientation.signs 2 0x84a1a371) = box17503_2_gram387_run0 :=
  box17503_2_gram387_run0_eq

private def box17503_2_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram387_run0 0 0 8 10 (-169684363381541) false).map Grid.toRows)
private def box17503_2_gram387_left : Option (Grid 11) := box17503_2_gram387_leftRows.map Grid.ofRows
private theorem box17503_2_gram387_left_eq : splitChild? row17503Orientation.signs box17503_2_gram387_run0 0 0 8 10 (-169684363381541) false = box17503_2_gram387_left := by decide +kernel

private def box17503_2_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram387_run0 0 0 8 10 (-169684363381541) true).map Grid.toRows)
private def box17503_2_gram387_right : Option (Grid 11) := box17503_2_gram387_rightRows.map Grid.ofRows
private theorem box17503_2_gram387_right_eq : splitChild? row17503Orientation.signs box17503_2_gram387_run0 0 0 8 10 (-169684363381541) true = box17503_2_gram387_right := by decide +kernel

private def box17503_2_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram387_left.bind (run row17503Orientation.signs 2 0x91a8a385))).map Grid.toRows)
private def box17503_2_gram388_run0 : Option (Grid 11) := box17503_2_gram388_run0Rows.map Grid.ofRows
private theorem box17503_2_gram388_run0_eq : (box17503_2_gram387_left.bind (run row17503Orientation.signs 2 0x91a8a385)) = box17503_2_gram388_run0 := by decide +kernel

private theorem box17503_2_gram388_run : box17503_2_gram387_left.bind (run row17503Orientation.signs 2 0x91a8a385) = box17503_2_gram388_run0 :=
  box17503_2_gram388_run0_eq

private def box17503_2_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram388_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram388_left : Option (Grid 11) := box17503_2_gram388_leftRows.map Grid.ofRows
private theorem box17503_2_gram388_left_eq : splitChild? row17503Orientation.signs box17503_2_gram388_run0 0 0 1 8 (120579426961502) false = box17503_2_gram388_left := by decide +kernel

private def box17503_2_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram388_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram388_right : Option (Grid 11) := box17503_2_gram388_rightRows.map Grid.ofRows
private theorem box17503_2_gram388_right_eq : splitChild? row17503Orientation.signs box17503_2_gram388_run0 0 0 1 8 (120579426961502) true = box17503_2_gram388_right := by decide +kernel

private def box17503_2_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram388_left.bind (run row17503Orientation.signs 8 0x2176619471836173645354a291a265929582637292a172a13281a271823187214280218053a87296427682a5a28574a192818231a32142103210729692a1748143813281218097a184a1a98140818031))).map Grid.toRows)
private def box17503_2_gram389_run0 : Option (Grid 11) := box17503_2_gram389_run0Rows.map Grid.ofRows
private theorem box17503_2_gram389_run0_eq : (box17503_2_gram388_left.bind (run row17503Orientation.signs 8 0x2176619471836173645354a291a265929582637292a172a13281a271823187214280218053a87296427682a5a28574a192818231a32142103210729692a1748143813281218097a184a1a98140818031)) = box17503_2_gram389_run0 := by decide +kernel

private def box17503_2_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram389_run0.bind (run row17503Orientation.signs 8 0x2176619471836173645354a291a265929582637292a172a13281a271823187214280218053a87296427682a5a28574a192818231a32142103210729692a17481))).map Grid.toRows)
private def box17503_2_gram389_run8 : Option (Grid 11) := box17503_2_gram389_run8Rows.map Grid.ofRows
private theorem box17503_2_gram389_run8_eq : (box17503_2_gram389_run0.bind (run row17503Orientation.signs 8 0x2176619471836173645354a291a265929582637292a172a13281a271823187214280218053a87296427682a5a28574a192818231a32142103210729692a17481)) = box17503_2_gram389_run8 := by decide +kernel

private def box17503_2_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram389_run8.bind (run row17503Orientation.signs 8 0x2176619471836173645354a291a265929582637292a172a13281a271823187214280218053a87296427682a5a28574a1))).map Grid.toRows)
private def box17503_2_gram389_run16 : Option (Grid 11) := box17503_2_gram389_run16Rows.map Grid.ofRows
private theorem box17503_2_gram389_run16_eq : (box17503_2_gram389_run8.bind (run row17503Orientation.signs 8 0x2176619471836173645354a291a265929582637292a172a13281a271823187214280218053a87296427682a5a28574a1)) = box17503_2_gram389_run16 := by decide +kernel

private def box17503_2_gram389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram389_run16.bind (run row17503Orientation.signs 8 0x2176619471836173645354a291a265929582637292a172a13281a27182318721))).map Grid.toRows)
private def box17503_2_gram389_run24 : Option (Grid 11) := box17503_2_gram389_run24Rows.map Grid.ofRows
private theorem box17503_2_gram389_run24_eq : (box17503_2_gram389_run16.bind (run row17503Orientation.signs 8 0x2176619471836173645354a291a265929582637292a172a13281a27182318721)) = box17503_2_gram389_run24 := by decide +kernel

private def box17503_2_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram389_run24.bind (run row17503Orientation.signs 8 0x2176619471836173645354a291a26592))).map Grid.toRows)
private def box17503_2_gram389_run32 : Option (Grid 11) := box17503_2_gram389_run32Rows.map Grid.ofRows
private theorem box17503_2_gram389_run32_eq : (box17503_2_gram389_run24.bind (run row17503Orientation.signs 8 0x2176619471836173645354a291a26592)) = box17503_2_gram389_run32 := by decide +kernel

private theorem box17503_2_gram389_run : box17503_2_gram388_left.bind (run row17503Orientation.signs 40 0x2176619471836173645354a291a265929582637292a172a13281a271823187214280218053a87296427682a5a28574a192818231a32142103210729692a1748143813281218097a184a1a98140818031) = box17503_2_gram389_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x2176619471836173645354a291a265929582637292a172a13281a271823187214280218053a87296427682a5a28574a192818231a32142103210729692a1748143813281218097a184a1a98140818031 box17503_2_gram389_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x2176619471836173645354a291a265929582637292a172a13281a271823187214280218053a87296427682a5a28574a192818231a32142103210729692a17481 box17503_2_gram389_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x2176619471836173645354a291a265929582637292a172a13281a271823187214280218053a87296427682a5a28574a1 box17503_2_gram389_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x2176619471836173645354a291a265929582637292a172a13281a27182318721 box17503_2_gram389_run24_eq (box17503_2_gram389_run32_eq))))

def box17503_2_gram389 : Tree 11 := .close 40 0x2176619471836173645354a291a265929582637292a172a13281a271823187214280218053a87296427682a5a28574a192818231a32142103210729692a1748143813281218097a184a1a98140818031
private theorem box17503_2_gram389_checked : box17503_2_gram389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram388_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram389_run (by decide +kernel)

private def box17503_2_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram388_right.bind (run row17503Orientation.signs 8 0xa3856194a67475a153a8519864a7a38595a374a1a37153a8a385718387a175a853a871a474a193814381a371a94191a87483718387a184a143818031))).map Grid.toRows)
private def box17503_2_gram390_run0 : Option (Grid 11) := box17503_2_gram390_run0Rows.map Grid.ofRows
private theorem box17503_2_gram390_run0_eq : (box17503_2_gram388_right.bind (run row17503Orientation.signs 8 0xa3856194a67475a153a8519864a7a38595a374a1a37153a8a385718387a175a853a871a474a193814381a371a94191a87483718387a184a143818031)) = box17503_2_gram390_run0 := by decide +kernel

private def box17503_2_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram390_run0.bind (run row17503Orientation.signs 8 0xa3856194a67475a153a8519864a7a38595a374a1a37153a8a385718387a175a853a871a474a193814381a371))).map Grid.toRows)
private def box17503_2_gram390_run8 : Option (Grid 11) := box17503_2_gram390_run8Rows.map Grid.ofRows
private theorem box17503_2_gram390_run8_eq : (box17503_2_gram390_run0.bind (run row17503Orientation.signs 8 0xa3856194a67475a153a8519864a7a38595a374a1a37153a8a385718387a175a853a871a474a193814381a371)) = box17503_2_gram390_run8 := by decide +kernel

private def box17503_2_gram390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram390_run8.bind (run row17503Orientation.signs 8 0xa3856194a67475a153a8519864a7a38595a374a1a37153a8a3857183))).map Grid.toRows)
private def box17503_2_gram390_run16 : Option (Grid 11) := box17503_2_gram390_run16Rows.map Grid.ofRows
private theorem box17503_2_gram390_run16_eq : (box17503_2_gram390_run8.bind (run row17503Orientation.signs 8 0xa3856194a67475a153a8519864a7a38595a374a1a37153a8a3857183)) = box17503_2_gram390_run16 := by decide +kernel

private def box17503_2_gram390_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram390_run16.bind (run row17503Orientation.signs 6 0xa3856194a67475a153a85198))).map Grid.toRows)
private def box17503_2_gram390_run24 : Option (Grid 11) := box17503_2_gram390_run24Rows.map Grid.ofRows
private theorem box17503_2_gram390_run24_eq : (box17503_2_gram390_run16.bind (run row17503Orientation.signs 6 0xa3856194a67475a153a85198)) = box17503_2_gram390_run24 := by decide +kernel

private theorem box17503_2_gram390_run : box17503_2_gram388_right.bind (run row17503Orientation.signs 30 0xa3856194a67475a153a8519864a7a38595a374a1a37153a8a385718387a175a853a871a474a193814381a371a94191a87483718387a184a143818031) = box17503_2_gram390_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa3856194a67475a153a8519864a7a38595a374a1a37153a8a385718387a175a853a871a474a193814381a371a94191a87483718387a184a143818031 box17503_2_gram390_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa3856194a67475a153a8519864a7a38595a374a1a37153a8a385718387a175a853a871a474a193814381a371 box17503_2_gram390_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa3856194a67475a153a8519864a7a38595a374a1a37153a8a3857183 box17503_2_gram390_run16_eq (box17503_2_gram390_run24_eq)))

private def box17503_2_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram390_run24 0 0 1 10 (105126949014548) false).map Grid.toRows)
private def box17503_2_gram390_left : Option (Grid 11) := box17503_2_gram390_leftRows.map Grid.ofRows
private theorem box17503_2_gram390_left_eq : splitChild? row17503Orientation.signs box17503_2_gram390_run24 0 0 1 10 (105126949014548) false = box17503_2_gram390_left := by decide +kernel

private def box17503_2_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram390_run24 0 0 1 10 (105126949014548) true).map Grid.toRows)
private def box17503_2_gram390_right : Option (Grid 11) := box17503_2_gram390_rightRows.map Grid.ofRows
private theorem box17503_2_gram390_right_eq : splitChild? row17503Orientation.signs box17503_2_gram390_run24 0 0 1 10 (105126949014548) true = box17503_2_gram390_right := by decide +kernel

private def box17503_2_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram390_left.bind (run row17503Orientation.signs 8 0xa15251323281a27172617251218082302130321061a921a953a851a85198a2967296927671a495a3718397a187a192a172a1a671a371a941))).map Grid.toRows)
private def box17503_2_gram391_run0 : Option (Grid 11) := box17503_2_gram391_run0Rows.map Grid.ofRows
private theorem box17503_2_gram391_run0_eq : (box17503_2_gram390_left.bind (run row17503Orientation.signs 8 0xa15251323281a27172617251218082302130321061a921a953a851a85198a2967296927671a495a3718397a187a192a172a1a671a371a941)) = box17503_2_gram391_run0 := by decide +kernel

private def box17503_2_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram391_run0.bind (run row17503Orientation.signs 8 0xa15251323281a27172617251218082302130321061a921a953a851a85198a2967296927671a495a3))).map Grid.toRows)
private def box17503_2_gram391_run8 : Option (Grid 11) := box17503_2_gram391_run8Rows.map Grid.ofRows
private theorem box17503_2_gram391_run8_eq : (box17503_2_gram391_run0.bind (run row17503Orientation.signs 8 0xa15251323281a27172617251218082302130321061a921a953a851a85198a2967296927671a495a3)) = box17503_2_gram391_run8 := by decide +kernel

private def box17503_2_gram391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram391_run8.bind (run row17503Orientation.signs 8 0xa15251323281a27172617251218082302130321061a921a9))).map Grid.toRows)
private def box17503_2_gram391_run16 : Option (Grid 11) := box17503_2_gram391_run16Rows.map Grid.ofRows
private theorem box17503_2_gram391_run16_eq : (box17503_2_gram391_run8.bind (run row17503Orientation.signs 8 0xa15251323281a27172617251218082302130321061a921a9)) = box17503_2_gram391_run16 := by decide +kernel

private def box17503_2_gram391_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram391_run16.bind (run row17503Orientation.signs 4 0xa15251323281a271))).map Grid.toRows)
private def box17503_2_gram391_run24 : Option (Grid 11) := box17503_2_gram391_run24Rows.map Grid.ofRows
private theorem box17503_2_gram391_run24_eq : (box17503_2_gram391_run16.bind (run row17503Orientation.signs 4 0xa15251323281a271)) = box17503_2_gram391_run24 := by decide +kernel

private theorem box17503_2_gram391_run : box17503_2_gram390_left.bind (run row17503Orientation.signs 28 0xa15251323281a27172617251218082302130321061a921a953a851a85198a2967296927671a495a3718397a187a192a172a1a671a371a941) = box17503_2_gram391_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa15251323281a27172617251218082302130321061a921a953a851a85198a2967296927671a495a3718397a187a192a172a1a671a371a941 box17503_2_gram391_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa15251323281a27172617251218082302130321061a921a953a851a85198a2967296927671a495a3 box17503_2_gram391_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa15251323281a27172617251218082302130321061a921a9 box17503_2_gram391_run16_eq (box17503_2_gram391_run24_eq)))

def box17503_2_gram391 : Tree 11 := .close 28 0xa15251323281a27172617251218082302130321061a921a953a851a85198a2967296927671a495a3718397a187a192a172a1a671a371a941
private theorem box17503_2_gram391_checked : box17503_2_gram391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram390_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram391_run (by decide +kernel)

private def box17503_2_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram390_right.bind (run row17503Orientation.signs 8 0x90766084605297a197819081867165719031703161a991a851a891a471a4508454a3718387a184a154a140a1a081a371))).map Grid.toRows)
private def box17503_2_gram392_run0 : Option (Grid 11) := box17503_2_gram392_run0Rows.map Grid.ofRows
private theorem box17503_2_gram392_run0_eq : (box17503_2_gram390_right.bind (run row17503Orientation.signs 8 0x90766084605297a197819081867165719031703161a991a851a891a471a4508454a3718387a184a154a140a1a081a371)) = box17503_2_gram392_run0 := by decide +kernel

private def box17503_2_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram392_run0.bind (run row17503Orientation.signs 8 0x90766084605297a197819081867165719031703161a991a851a891a471a45084))).map Grid.toRows)
private def box17503_2_gram392_run8 : Option (Grid 11) := box17503_2_gram392_run8Rows.map Grid.ofRows
private theorem box17503_2_gram392_run8_eq : (box17503_2_gram392_run0.bind (run row17503Orientation.signs 8 0x90766084605297a197819081867165719031703161a991a851a891a471a45084)) = box17503_2_gram392_run8 := by decide +kernel

private def box17503_2_gram392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram392_run8.bind (run row17503Orientation.signs 8 0x90766084605297a19781908186716571))).map Grid.toRows)
private def box17503_2_gram392_run16 : Option (Grid 11) := box17503_2_gram392_run16Rows.map Grid.ofRows
private theorem box17503_2_gram392_run16_eq : (box17503_2_gram392_run8.bind (run row17503Orientation.signs 8 0x90766084605297a19781908186716571)) = box17503_2_gram392_run16 := by decide +kernel

private theorem box17503_2_gram392_run : box17503_2_gram390_right.bind (run row17503Orientation.signs 24 0x90766084605297a197819081867165719031703161a991a851a891a471a4508454a3718387a184a154a140a1a081a371) = box17503_2_gram392_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x90766084605297a197819081867165719031703161a991a851a891a471a4508454a3718387a184a154a140a1a081a371 box17503_2_gram392_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x90766084605297a197819081867165719031703161a991a851a891a471a45084 box17503_2_gram392_run8_eq (box17503_2_gram392_run16_eq))

def box17503_2_gram392 : Tree 11 := .close 24 0x90766084605297a197819081867165719031703161a991a851a891a471a4508454a3718387a184a154a140a1a081a371
private theorem box17503_2_gram392_checked : box17503_2_gram392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram390_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram392_run (by decide +kernel)

def box17503_2_gram390 : Tree 11 := .split 30 0xa3856194a67475a153a8519864a7a38595a374a1a37153a8a385718387a175a853a871a474a193814381a371a94191a87483718387a184a143818031 1 10 (105126949014548) box17503_2_gram391 box17503_2_gram392
private theorem box17503_2_gram390_checked : box17503_2_gram390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram388_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram390_run box17503_2_gram390_left_eq box17503_2_gram390_right_eq box17503_2_gram391_checked box17503_2_gram392_checked

def box17503_2_gram388 : Tree 11 := .split 2 0x91a8a385 1 8 (120579426961502) box17503_2_gram389 box17503_2_gram390
private theorem box17503_2_gram388_checked : box17503_2_gram388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram387_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram388_run box17503_2_gram388_left_eq box17503_2_gram388_right_eq box17503_2_gram389_checked box17503_2_gram390_checked

private theorem box17503_2_gram393_run : box17503_2_gram387_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram387_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram387_right

private def box17503_2_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram387_right 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram393_left : Option (Grid 11) := box17503_2_gram393_leftRows.map Grid.ofRows
private theorem box17503_2_gram393_left_eq : splitChild? row17503Orientation.signs box17503_2_gram387_right 0 0 1 8 (120579426961502) false = box17503_2_gram393_left := by decide +kernel

private def box17503_2_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram387_right 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram393_right : Option (Grid 11) := box17503_2_gram393_rightRows.map Grid.ofRows
private theorem box17503_2_gram393_right_eq : splitChild? row17503Orientation.signs box17503_2_gram387_right 0 0 1 8 (120579426961502) true = box17503_2_gram393_right := by decide +kernel

private def box17503_2_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram393_left.bind (run row17503Orientation.signs 8 0x21766194645354a291a265929582637292a172a142a1a94121306120321053a872969276a28591a292a172a132818231a321218082a5a28582314210321043812180918484a1a98140818031))).map Grid.toRows)
private def box17503_2_gram394_run0 : Option (Grid 11) := box17503_2_gram394_run0Rows.map Grid.ofRows
private theorem box17503_2_gram394_run0_eq : (box17503_2_gram393_left.bind (run row17503Orientation.signs 8 0x21766194645354a291a265929582637292a172a142a1a94121306120321053a872969276a28591a292a172a132818231a321218082a5a28582314210321043812180918484a1a98140818031)) = box17503_2_gram394_run0 := by decide +kernel

private def box17503_2_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram394_run0.bind (run row17503Orientation.signs 8 0x21766194645354a291a265929582637292a172a142a1a94121306120321053a872969276a28591a292a172a132818231a321218082a5a28582314210))).map Grid.toRows)
private def box17503_2_gram394_run8 : Option (Grid 11) := box17503_2_gram394_run8Rows.map Grid.ofRows
private theorem box17503_2_gram394_run8_eq : (box17503_2_gram394_run0.bind (run row17503Orientation.signs 8 0x21766194645354a291a265929582637292a172a142a1a94121306120321053a872969276a28591a292a172a132818231a321218082a5a28582314210)) = box17503_2_gram394_run8 := by decide +kernel

private def box17503_2_gram394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram394_run8.bind (run row17503Orientation.signs 8 0x21766194645354a291a265929582637292a172a142a1a94121306120321053a872969276a28591a292a172a1))).map Grid.toRows)
private def box17503_2_gram394_run16 : Option (Grid 11) := box17503_2_gram394_run16Rows.map Grid.ofRows
private theorem box17503_2_gram394_run16_eq : (box17503_2_gram394_run8.bind (run row17503Orientation.signs 8 0x21766194645354a291a265929582637292a172a142a1a94121306120321053a872969276a28591a292a172a1)) = box17503_2_gram394_run16 := by decide +kernel

private def box17503_2_gram394_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram394_run16.bind (run row17503Orientation.signs 8 0x21766194645354a291a265929582637292a172a142a1a94121306120))).map Grid.toRows)
private def box17503_2_gram394_run24 : Option (Grid 11) := box17503_2_gram394_run24Rows.map Grid.ofRows
private theorem box17503_2_gram394_run24_eq : (box17503_2_gram394_run16.bind (run row17503Orientation.signs 8 0x21766194645354a291a265929582637292a172a142a1a94121306120)) = box17503_2_gram394_run24 := by decide +kernel

private def box17503_2_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram394_run24.bind (run row17503Orientation.signs 6 0x21766194645354a291a26592))).map Grid.toRows)
private def box17503_2_gram394_run32 : Option (Grid 11) := box17503_2_gram394_run32Rows.map Grid.ofRows
private theorem box17503_2_gram394_run32_eq : (box17503_2_gram394_run24.bind (run row17503Orientation.signs 6 0x21766194645354a291a26592)) = box17503_2_gram394_run32 := by decide +kernel

private theorem box17503_2_gram394_run : box17503_2_gram393_left.bind (run row17503Orientation.signs 38 0x21766194645354a291a265929582637292a172a142a1a94121306120321053a872969276a28591a292a172a132818231a321218082a5a28582314210321043812180918484a1a98140818031) = box17503_2_gram394_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x21766194645354a291a265929582637292a172a142a1a94121306120321053a872969276a28591a292a172a132818231a321218082a5a28582314210321043812180918484a1a98140818031 box17503_2_gram394_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x21766194645354a291a265929582637292a172a142a1a94121306120321053a872969276a28591a292a172a132818231a321218082a5a28582314210 box17503_2_gram394_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x21766194645354a291a265929582637292a172a142a1a94121306120321053a872969276a28591a292a172a1 box17503_2_gram394_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x21766194645354a291a265929582637292a172a142a1a94121306120 box17503_2_gram394_run24_eq (box17503_2_gram394_run32_eq))))

def box17503_2_gram394 : Tree 11 := .close 38 0x21766194645354a291a265929582637292a172a142a1a94121306120321053a872969276a28591a292a172a132818231a321218082a5a28582314210321043812180918484a1a98140818031
private theorem box17503_2_gram394_checked : box17503_2_gram394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram393_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram394_run (by decide +kernel)

private def box17503_2_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram393_right.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_2_gram395_run0 : Option (Grid 11) := box17503_2_gram395_run0Rows.map Grid.ofRows
private theorem box17503_2_gram395_run0_eq : (box17503_2_gram393_right.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_2_gram395_run0 := by decide +kernel

private theorem box17503_2_gram395_run : box17503_2_gram393_right.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_2_gram395_run0 :=
  box17503_2_gram395_run0_eq

private def box17503_2_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram395_run0 0 0 8 10 (-156772880508143) false).map Grid.toRows)
private def box17503_2_gram395_left : Option (Grid 11) := box17503_2_gram395_leftRows.map Grid.ofRows
private theorem box17503_2_gram395_left_eq : splitChild? row17503Orientation.signs box17503_2_gram395_run0 0 0 8 10 (-156772880508143) false = box17503_2_gram395_left := by decide +kernel

private def box17503_2_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram395_run0 0 0 8 10 (-156772880508143) true).map Grid.toRows)
private def box17503_2_gram395_right : Option (Grid 11) := box17503_2_gram395_rightRows.map Grid.ofRows
private theorem box17503_2_gram395_right_eq : splitChild? row17503Orientation.signs box17503_2_gram395_run0 0 0 8 10 (-156772880508143) true = box17503_2_gram395_right := by decide +kernel

private def box17503_2_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram395_left.bind (run row17503Orientation.signs 8 0x53a8a3857483438153a891a851a887a184a1a081))).map Grid.toRows)
private def box17503_2_gram396_run0 : Option (Grid 11) := box17503_2_gram396_run0Rows.map Grid.ofRows
private theorem box17503_2_gram396_run0_eq : (box17503_2_gram395_left.bind (run row17503Orientation.signs 8 0x53a8a3857483438153a891a851a887a184a1a081)) = box17503_2_gram396_run0 := by decide +kernel

private def box17503_2_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram396_run0.bind (run row17503Orientation.signs 2 0x53a8a385))).map Grid.toRows)
private def box17503_2_gram396_run8 : Option (Grid 11) := box17503_2_gram396_run8Rows.map Grid.ofRows
private theorem box17503_2_gram396_run8_eq : (box17503_2_gram396_run0.bind (run row17503Orientation.signs 2 0x53a8a385)) = box17503_2_gram396_run8 := by decide +kernel

private theorem box17503_2_gram396_run : box17503_2_gram395_left.bind (run row17503Orientation.signs 10 0x53a8a3857483438153a891a851a887a184a1a081) = box17503_2_gram396_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x53a8a3857483438153a891a851a887a184a1a081 box17503_2_gram396_run0_eq (box17503_2_gram396_run8_eq)

private def box17503_2_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram396_run8 0 0 1 10 (105126949014548) false).map Grid.toRows)
private def box17503_2_gram396_left : Option (Grid 11) := box17503_2_gram396_leftRows.map Grid.ofRows
private theorem box17503_2_gram396_left_eq : splitChild? row17503Orientation.signs box17503_2_gram396_run8 0 0 1 10 (105126949014548) false = box17503_2_gram396_left := by decide +kernel

private def box17503_2_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram396_run8 0 0 1 10 (105126949014548) true).map Grid.toRows)
private def box17503_2_gram396_right : Option (Grid 11) := box17503_2_gram396_rightRows.map Grid.ofRows
private theorem box17503_2_gram396_right_eq : splitChild? row17503Orientation.signs box17503_2_gram396_run8 0 0 1 10 (105126949014548) true = box17503_2_gram396_right := by decide +kernel

private def box17503_2_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram396_left.bind (run row17503Orientation.signs 8 0xa61061a9a0855062605260a1a6716571612061a9605275a1a671657161a9518375a1a67153a8a3856194a674518353a850a864a774a1a371a041403175a8718387a1438151a871a4504384a174a154a1a941))).map Grid.toRows)
private def box17503_2_gram397_run0 : Option (Grid 11) := box17503_2_gram397_run0Rows.map Grid.ofRows
private theorem box17503_2_gram397_run0_eq : (box17503_2_gram396_left.bind (run row17503Orientation.signs 8 0xa61061a9a0855062605260a1a6716571612061a9605275a1a671657161a9518375a1a67153a8a3856194a674518353a850a864a774a1a371a041403175a8718387a1438151a871a4504384a174a154a1a941)) = box17503_2_gram397_run0 := by decide +kernel

private def box17503_2_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram397_run0.bind (run row17503Orientation.signs 8 0xa61061a9a0855062605260a1a6716571612061a9605275a1a671657161a9518375a1a67153a8a3856194a674518353a850a864a774a1a371a041403175a8718387a1))).map Grid.toRows)
private def box17503_2_gram397_run8 : Option (Grid 11) := box17503_2_gram397_run8Rows.map Grid.ofRows
private theorem box17503_2_gram397_run8_eq : (box17503_2_gram397_run0.bind (run row17503Orientation.signs 8 0xa61061a9a0855062605260a1a6716571612061a9605275a1a671657161a9518375a1a67153a8a3856194a674518353a850a864a774a1a371a041403175a8718387a1)) = box17503_2_gram397_run8 := by decide +kernel

private def box17503_2_gram397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram397_run8.bind (run row17503Orientation.signs 8 0xa61061a9a0855062605260a1a6716571612061a9605275a1a671657161a9518375a1a67153a8a3856194a674518353a850a8))).map Grid.toRows)
private def box17503_2_gram397_run16 : Option (Grid 11) := box17503_2_gram397_run16Rows.map Grid.ofRows
private theorem box17503_2_gram397_run16_eq : (box17503_2_gram397_run8.bind (run row17503Orientation.signs 8 0xa61061a9a0855062605260a1a6716571612061a9605275a1a671657161a9518375a1a67153a8a3856194a674518353a850a8)) = box17503_2_gram397_run16 := by decide +kernel

private def box17503_2_gram397_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram397_run16.bind (run row17503Orientation.signs 8 0xa61061a9a0855062605260a1a6716571612061a9605275a1a671657161a9518375a1))).map Grid.toRows)
private def box17503_2_gram397_run24 : Option (Grid 11) := box17503_2_gram397_run24Rows.map Grid.ofRows
private theorem box17503_2_gram397_run24_eq : (box17503_2_gram397_run16.bind (run row17503Orientation.signs 8 0xa61061a9a0855062605260a1a6716571612061a9605275a1a671657161a9518375a1)) = box17503_2_gram397_run24 := by decide +kernel

private def box17503_2_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram397_run24.bind (run row17503Orientation.signs 8 0xa61061a9a0855062605260a1a67165716120))).map Grid.toRows)
private def box17503_2_gram397_run32 : Option (Grid 11) := box17503_2_gram397_run32Rows.map Grid.ofRows
private theorem box17503_2_gram397_run32_eq : (box17503_2_gram397_run24.bind (run row17503Orientation.signs 8 0xa61061a9a0855062605260a1a67165716120)) = box17503_2_gram397_run32 := by decide +kernel

private def box17503_2_gram397_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram397_run32.bind (run row17503Orientation.signs 1 0xa610))).map Grid.toRows)
private def box17503_2_gram397_run40 : Option (Grid 11) := box17503_2_gram397_run40Rows.map Grid.ofRows
private theorem box17503_2_gram397_run40_eq : (box17503_2_gram397_run32.bind (run row17503Orientation.signs 1 0xa610)) = box17503_2_gram397_run40 := by decide +kernel

private theorem box17503_2_gram397_run : box17503_2_gram396_left.bind (run row17503Orientation.signs 41 0xa61061a9a0855062605260a1a6716571612061a9605275a1a671657161a9518375a1a67153a8a3856194a674518353a850a864a774a1a371a041403175a8718387a1438151a871a4504384a174a154a1a941) = box17503_2_gram397_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa61061a9a0855062605260a1a6716571612061a9605275a1a671657161a9518375a1a67153a8a3856194a674518353a850a864a774a1a371a041403175a8718387a1438151a871a4504384a174a154a1a941 box17503_2_gram397_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa61061a9a0855062605260a1a6716571612061a9605275a1a671657161a9518375a1a67153a8a3856194a674518353a850a864a774a1a371a041403175a8718387a1 box17503_2_gram397_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa61061a9a0855062605260a1a6716571612061a9605275a1a671657161a9518375a1a67153a8a3856194a674518353a850a8 box17503_2_gram397_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa61061a9a0855062605260a1a6716571612061a9605275a1a671657161a9518375a1 box17503_2_gram397_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa61061a9a0855062605260a1a67165716120 box17503_2_gram397_run32_eq (box17503_2_gram397_run40_eq)))))

def box17503_2_gram397 : Tree 11 := .close 41 0xa61061a9a0855062605260a1a6716571612061a9605275a1a671657161a9518375a1a67153a8a3856194a674518353a850a864a774a1a371a041403175a8718387a1438151a871a4504384a174a154a1a941
private theorem box17503_2_gram397_checked : box17503_2_gram397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram396_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram397_run (by decide +kernel)

private def box17503_2_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram396_right.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a38597a1a371a2717296718397a187a192a1a94191a891a471a4718387a174a1))).map Grid.toRows)
private def box17503_2_gram398_run0 : Option (Grid 11) := box17503_2_gram398_run0Rows.map Grid.ofRows
private theorem box17503_2_gram398_run0_eq : (box17503_2_gram396_right.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a38597a1a371a2717296718397a187a192a1a94191a891a471a4718387a174a1)) = box17503_2_gram398_run0 := by decide +kernel

private def box17503_2_gram398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram398_run0.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a38597a1a371a2717296718397a187a1))).map Grid.toRows)
private def box17503_2_gram398_run8 : Option (Grid 11) := box17503_2_gram398_run8Rows.map Grid.ofRows
private theorem box17503_2_gram398_run8_eq : (box17503_2_gram398_run0.bind (run row17503Orientation.signs 8 0x321032a82187729682a5a38597a1a371a2717296718397a187a1)) = box17503_2_gram398_run8 := by decide +kernel

private def box17503_2_gram398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram398_run8.bind (run row17503Orientation.signs 5 0x321032a82187729682a5))).map Grid.toRows)
private def box17503_2_gram398_run16 : Option (Grid 11) := box17503_2_gram398_run16Rows.map Grid.ofRows
private theorem box17503_2_gram398_run16_eq : (box17503_2_gram398_run8.bind (run row17503Orientation.signs 5 0x321032a82187729682a5)) = box17503_2_gram398_run16 := by decide +kernel

private theorem box17503_2_gram398_run : box17503_2_gram396_right.bind (run row17503Orientation.signs 21 0x321032a82187729682a5a38597a1a371a2717296718397a187a192a1a94191a891a471a4718387a174a1) = box17503_2_gram398_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a82187729682a5a38597a1a371a2717296718397a187a192a1a94191a891a471a4718387a174a1 box17503_2_gram398_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a82187729682a5a38597a1a371a2717296718397a187a1 box17503_2_gram398_run8_eq (box17503_2_gram398_run16_eq))

def box17503_2_gram398 : Tree 11 := .close 21 0x321032a82187729682a5a38597a1a371a2717296718397a187a192a1a94191a891a471a4718387a174a1
private theorem box17503_2_gram398_checked : box17503_2_gram398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram396_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram398_run (by decide +kernel)

def box17503_2_gram396 : Tree 11 := .split 10 0x53a8a3857483438153a891a851a887a184a1a081 1 10 (105126949014548) box17503_2_gram397 box17503_2_gram398
private theorem box17503_2_gram396_checked : box17503_2_gram396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram395_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram396_run box17503_2_gram396_left_eq box17503_2_gram396_right_eq box17503_2_gram397_checked box17503_2_gram398_checked

private def box17503_2_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram395_right.bind (run row17503Orientation.signs 7 0x53a8a3859083938175a891a851a8))).map Grid.toRows)
private def box17503_2_gram399_run0 : Option (Grid 11) := box17503_2_gram399_run0Rows.map Grid.ofRows
private theorem box17503_2_gram399_run0_eq : (box17503_2_gram395_right.bind (run row17503Orientation.signs 7 0x53a8a3859083938175a891a851a8)) = box17503_2_gram399_run0 := by decide +kernel

private theorem box17503_2_gram399_run : box17503_2_gram395_right.bind (run row17503Orientation.signs 7 0x53a8a3859083938175a891a851a8) = box17503_2_gram399_run0 :=
  box17503_2_gram399_run0_eq

private def box17503_2_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram399_run0 0 0 1 10 (105126949014548) false).map Grid.toRows)
private def box17503_2_gram399_left : Option (Grid 11) := box17503_2_gram399_leftRows.map Grid.ofRows
private theorem box17503_2_gram399_left_eq : splitChild? row17503Orientation.signs box17503_2_gram399_run0 0 0 1 10 (105126949014548) false = box17503_2_gram399_left := by decide +kernel

private def box17503_2_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram399_run0 0 0 1 10 (105126949014548) true).map Grid.toRows)
private def box17503_2_gram399_right : Option (Grid 11) := box17503_2_gram399_rightRows.map Grid.ofRows
private theorem box17503_2_gram399_right_eq : splitChild? row17503Orientation.signs box17503_2_gram399_run0 0 0 1 10 (105126949014548) true = box17503_2_gram399_right := by decide +kernel

private def box17503_2_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram399_left.bind (run row17503Orientation.signs 8 0xa04171a474a174814081745375a184a154a1))).map Grid.toRows)
private def box17503_2_gram400_run0 : Option (Grid 11) := box17503_2_gram400_run0Rows.map Grid.ofRows
private theorem box17503_2_gram400_run0_eq : (box17503_2_gram399_left.bind (run row17503Orientation.signs 8 0xa04171a474a174814081745375a184a154a1)) = box17503_2_gram400_run0 := by decide +kernel

private def box17503_2_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram400_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_2_gram400_run8 : Option (Grid 11) := box17503_2_gram400_run8Rows.map Grid.ofRows
private theorem box17503_2_gram400_run8_eq : (box17503_2_gram400_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_2_gram400_run8 := by decide +kernel

private theorem box17503_2_gram400_run : box17503_2_gram399_left.bind (run row17503Orientation.signs 9 0xa04171a474a174814081745375a184a154a1) = box17503_2_gram400_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa04171a474a174814081745375a184a154a1 box17503_2_gram400_run0_eq (box17503_2_gram400_run8_eq)

private def box17503_2_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram400_run8 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram400_left : Option (Grid 11) := box17503_2_gram400_leftRows.map Grid.ofRows
private theorem box17503_2_gram400_left_eq : splitChild? row17503Orientation.signs box17503_2_gram400_run8 0 0 1 8 (133067410655974) false = box17503_2_gram400_left := by decide +kernel

private def box17503_2_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram400_run8 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram400_right : Option (Grid 11) := box17503_2_gram400_rightRows.map Grid.ofRows
private theorem box17503_2_gram400_right_eq : splitChild? row17503Orientation.signs box17503_2_gram400_run8 0 0 1 8 (133067410655974) true = box17503_2_gram400_right := by decide +kernel

private def box17503_2_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram400_left.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a1978172814081a2518731703182a0a980218051a850a851879184908487a184a190a170a140a1a981a0818031))).map Grid.toRows)
private def box17503_2_gram401_run0 : Option (Grid 11) := box17503_2_gram401_run0Rows.map Grid.ofRows
private theorem box17503_2_gram401_run0_eq : (box17503_2_gram400_left.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a1978172814081a2518731703182a0a980218051a850a851879184908487a184a190a170a140a1a981a0818031)) = box17503_2_gram401_run0 := by decide +kernel

private def box17503_2_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram401_run0.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a1978172814081a2518731703182a0a980218051a850a8518791849084))).map Grid.toRows)
private def box17503_2_gram401_run8 : Option (Grid 11) := box17503_2_gram401_run8Rows.map Grid.ofRows
private theorem box17503_2_gram401_run8_eq : (box17503_2_gram401_run0.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a1978172814081a2518731703182a0a980218051a850a8518791849084)) = box17503_2_gram401_run8 := by decide +kernel

private def box17503_2_gram401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram401_run8.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a1978172814081a25187317031))).map Grid.toRows)
private def box17503_2_gram401_run16 : Option (Grid 11) := box17503_2_gram401_run16Rows.map Grid.ofRows
private theorem box17503_2_gram401_run16_eq : (box17503_2_gram401_run8.bind (run row17503Orientation.signs 8 0x90769084608486929762605292a1978172814081a25187317031)) = box17503_2_gram401_run16 := by decide +kernel

private def box17503_2_gram401_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram401_run16.bind (run row17503Orientation.signs 5 0x90769084608486929762))).map Grid.toRows)
private def box17503_2_gram401_run24 : Option (Grid 11) := box17503_2_gram401_run24Rows.map Grid.ofRows
private theorem box17503_2_gram401_run24_eq : (box17503_2_gram401_run16.bind (run row17503Orientation.signs 5 0x90769084608486929762)) = box17503_2_gram401_run24 := by decide +kernel

private theorem box17503_2_gram401_run : box17503_2_gram400_left.bind (run row17503Orientation.signs 29 0x90769084608486929762605292a1978172814081a2518731703182a0a980218051a850a851879184908487a184a190a170a140a1a981a0818031) = box17503_2_gram401_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90769084608486929762605292a1978172814081a2518731703182a0a980218051a850a851879184908487a184a190a170a140a1a981a0818031 box17503_2_gram401_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90769084608486929762605292a1978172814081a2518731703182a0a980218051a850a8518791849084 box17503_2_gram401_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90769084608486929762605292a1978172814081a25187317031 box17503_2_gram401_run16_eq (box17503_2_gram401_run24_eq)))

def box17503_2_gram401 : Tree 11 := .close 29 0x90769084608486929762605292a1978172814081a2518731703182a0a980218051a850a851879184908487a184a190a170a140a1a981a0818031
private theorem box17503_2_gram401_checked : box17503_2_gram401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram400_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram401_run (by decide +kernel)

private def box17503_2_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram400_right.bind (run row17503Orientation.signs 8 0x21a77296a285718397a187a192a1a25182a021a0512051a850a89184a981a0818031))).map Grid.toRows)
private def box17503_2_gram402_run0 : Option (Grid 11) := box17503_2_gram402_run0Rows.map Grid.ofRows
private theorem box17503_2_gram402_run0_eq : (box17503_2_gram400_right.bind (run row17503Orientation.signs 8 0x21a77296a285718397a187a192a1a25182a021a0512051a850a89184a981a0818031)) = box17503_2_gram402_run0 := by decide +kernel

private def box17503_2_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram402_run0.bind (run row17503Orientation.signs 8 0x21a77296a285718397a187a192a1a25182a0))).map Grid.toRows)
private def box17503_2_gram402_run8 : Option (Grid 11) := box17503_2_gram402_run8Rows.map Grid.ofRows
private theorem box17503_2_gram402_run8_eq : (box17503_2_gram402_run0.bind (run row17503Orientation.signs 8 0x21a77296a285718397a187a192a1a25182a0)) = box17503_2_gram402_run8 := by decide +kernel

private def box17503_2_gram402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram402_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_2_gram402_run16 : Option (Grid 11) := box17503_2_gram402_run16Rows.map Grid.ofRows
private theorem box17503_2_gram402_run16_eq : (box17503_2_gram402_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_2_gram402_run16 := by decide +kernel

private theorem box17503_2_gram402_run : box17503_2_gram400_right.bind (run row17503Orientation.signs 17 0x21a77296a285718397a187a192a1a25182a021a0512051a850a89184a981a0818031) = box17503_2_gram402_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a285718397a187a192a1a25182a021a0512051a850a89184a981a0818031 box17503_2_gram402_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a285718397a187a192a1a25182a0 box17503_2_gram402_run8_eq (box17503_2_gram402_run16_eq))

def box17503_2_gram402 : Tree 11 := .close 17 0x21a77296a285718397a187a192a1a25182a021a0512051a850a89184a981a0818031
private theorem box17503_2_gram402_checked : box17503_2_gram402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram400_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram402_run (by decide +kernel)

def box17503_2_gram400 : Tree 11 := .split 9 0xa04171a474a174814081745375a184a154a1 1 8 (133067410655974) box17503_2_gram401 box17503_2_gram402
private theorem box17503_2_gram400_checked : box17503_2_gram400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram399_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram400_run box17503_2_gram400_left_eq box17503_2_gram400_right_eq box17503_2_gram401_checked box17503_2_gram402_checked

private def box17503_2_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram399_right.bind (run row17503Orientation.signs 8 0x53a8a3857483504354a190a14381a94191a851a891a451a487a184a1a381a081))).map Grid.toRows)
private def box17503_2_gram403_run0 : Option (Grid 11) := box17503_2_gram403_run0Rows.map Grid.ofRows
private theorem box17503_2_gram403_run0_eq : (box17503_2_gram399_right.bind (run row17503Orientation.signs 8 0x53a8a3857483504354a190a14381a94191a851a891a451a487a184a1a381a081)) = box17503_2_gram403_run0 := by decide +kernel

private def box17503_2_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram403_run0.bind (run row17503Orientation.signs 8 0x53a8a3857483504354a190a14381a941))).map Grid.toRows)
private def box17503_2_gram403_run8 : Option (Grid 11) := box17503_2_gram403_run8Rows.map Grid.ofRows
private theorem box17503_2_gram403_run8_eq : (box17503_2_gram403_run0.bind (run row17503Orientation.signs 8 0x53a8a3857483504354a190a14381a941)) = box17503_2_gram403_run8 := by decide +kernel

private theorem box17503_2_gram403_run : box17503_2_gram399_right.bind (run row17503Orientation.signs 16 0x53a8a3857483504354a190a14381a94191a851a891a451a487a184a1a381a081) = box17503_2_gram403_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x53a8a3857483504354a190a14381a94191a851a891a451a487a184a1a381a081 box17503_2_gram403_run0_eq (box17503_2_gram403_run8_eq)

private def box17503_2_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram403_run8 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram403_left : Option (Grid 11) := box17503_2_gram403_leftRows.map Grid.ofRows
private theorem box17503_2_gram403_left_eq : splitChild? row17503Orientation.signs box17503_2_gram403_run8 0 0 1 8 (133067410655974) false = box17503_2_gram403_left := by decide +kernel

private def box17503_2_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram403_run8 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram403_right : Option (Grid 11) := box17503_2_gram403_rightRows.map Grid.ofRows
private theorem box17503_2_gram403_right_eq : splitChild? row17503Orientation.signs box17503_2_gram403_run8 0 0 1 8 (133067410655974) true = box17503_2_gram403_right := by decide +kernel

private def box17503_2_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram403_left.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a172a1a251218051a8519871a4954374a1748193818031))).map Grid.toRows)
private def box17503_2_gram404_run0 : Option (Grid 11) := box17503_2_gram404_run0Rows.map Grid.ofRows
private theorem box17503_2_gram404_run0_eq : (box17503_2_gram403_left.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a172a1a251218051a8519871a4954374a1748193818031)) = box17503_2_gram404_run0 := by decide +kernel

private def box17503_2_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram404_run0.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a172a1a2512180))).map Grid.toRows)
private def box17503_2_gram404_run8 : Option (Grid 11) := box17503_2_gram404_run8Rows.map Grid.ofRows
private theorem box17503_2_gram404_run8_eq : (box17503_2_gram404_run0.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a172a1a2512180)) = box17503_2_gram404_run8 := by decide +kernel

private def box17503_2_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram404_run8.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_2_gram404_run16 : Option (Grid 11) := box17503_2_gram404_run16Rows.map Grid.ofRows
private theorem box17503_2_gram404_run16_eq : (box17503_2_gram404_run8.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_2_gram404_run16 := by decide +kernel

private theorem box17503_2_gram404_run : box17503_2_gram403_left.bind (run row17503Orientation.signs 20 0x21a72197729692767183976297a187a192a172a1a251218051a8519871a4954374a1748193818031) = box17503_2_gram404_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a72197729692767183976297a187a192a172a1a251218051a8519871a4954374a1748193818031 box17503_2_gram404_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a72197729692767183976297a187a192a172a1a2512180 box17503_2_gram404_run8_eq (box17503_2_gram404_run16_eq))

def box17503_2_gram404 : Tree 11 := .close 20 0x21a72197729692767183976297a187a192a172a1a251218051a8519871a4954374a1748193818031
private theorem box17503_2_gram404_checked : box17503_2_gram404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram403_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram404_run (by decide +kernel)

private def box17503_2_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram403_right.bind (run row17503Orientation.signs 8 0x9076708387539762605297a175a192a16571a271a2517251703153a85198729661947183954397a187a175a154a192a193814381a371a94191a851a850a8519864a771a491847183954387a184a174a1748193814381a08190818031))).map Grid.toRows)
private def box17503_2_gram405_run0 : Option (Grid 11) := box17503_2_gram405_run0Rows.map Grid.ofRows
private theorem box17503_2_gram405_run0_eq : (box17503_2_gram403_right.bind (run row17503Orientation.signs 8 0x9076708387539762605297a175a192a16571a271a2517251703153a85198729661947183954397a187a175a154a192a193814381a371a94191a851a850a8519864a771a491847183954387a184a174a1748193814381a08190818031)) = box17503_2_gram405_run0 := by decide +kernel

private def box17503_2_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram405_run0.bind (run row17503Orientation.signs 8 0x9076708387539762605297a175a192a16571a271a2517251703153a85198729661947183954397a187a175a154a192a193814381a371a94191a851a850a8519864a771a491847183954387a1))).map Grid.toRows)
private def box17503_2_gram405_run8 : Option (Grid 11) := box17503_2_gram405_run8Rows.map Grid.ofRows
private theorem box17503_2_gram405_run8_eq : (box17503_2_gram405_run0.bind (run row17503Orientation.signs 8 0x9076708387539762605297a175a192a16571a271a2517251703153a85198729661947183954397a187a175a154a192a193814381a371a94191a851a850a8519864a771a491847183954387a1)) = box17503_2_gram405_run8 := by decide +kernel

private def box17503_2_gram405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram405_run8.bind (run row17503Orientation.signs 8 0x9076708387539762605297a175a192a16571a271a2517251703153a85198729661947183954397a187a175a154a192a193814381a371a94191a851a8))).map Grid.toRows)
private def box17503_2_gram405_run16 : Option (Grid 11) := box17503_2_gram405_run16Rows.map Grid.ofRows
private theorem box17503_2_gram405_run16_eq : (box17503_2_gram405_run8.bind (run row17503Orientation.signs 8 0x9076708387539762605297a175a192a16571a271a2517251703153a85198729661947183954397a187a175a154a192a193814381a371a94191a851a8)) = box17503_2_gram405_run16 := by decide +kernel

private def box17503_2_gram405_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram405_run16.bind (run row17503Orientation.signs 8 0x9076708387539762605297a175a192a16571a271a2517251703153a85198729661947183954397a187a175a1))).map Grid.toRows)
private def box17503_2_gram405_run24 : Option (Grid 11) := box17503_2_gram405_run24Rows.map Grid.ofRows
private theorem box17503_2_gram405_run24_eq : (box17503_2_gram405_run16.bind (run row17503Orientation.signs 8 0x9076708387539762605297a175a192a16571a271a2517251703153a85198729661947183954397a187a175a1)) = box17503_2_gram405_run24 := by decide +kernel

private def box17503_2_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram405_run24.bind (run row17503Orientation.signs 8 0x9076708387539762605297a175a192a16571a271a2517251703153a8))).map Grid.toRows)
private def box17503_2_gram405_run32 : Option (Grid 11) := box17503_2_gram405_run32Rows.map Grid.ofRows
private theorem box17503_2_gram405_run32_eq : (box17503_2_gram405_run24.bind (run row17503Orientation.signs 8 0x9076708387539762605297a175a192a16571a271a2517251703153a8)) = box17503_2_gram405_run32 := by decide +kernel

private def box17503_2_gram405_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram405_run32.bind (run row17503Orientation.signs 6 0x9076708387539762605297a1))).map Grid.toRows)
private def box17503_2_gram405_run40 : Option (Grid 11) := box17503_2_gram405_run40Rows.map Grid.ofRows
private theorem box17503_2_gram405_run40_eq : (box17503_2_gram405_run32.bind (run row17503Orientation.signs 6 0x9076708387539762605297a1)) = box17503_2_gram405_run40 := by decide +kernel

private theorem box17503_2_gram405_run : box17503_2_gram403_right.bind (run row17503Orientation.signs 46 0x9076708387539762605297a175a192a16571a271a2517251703153a85198729661947183954397a187a175a154a192a193814381a371a94191a851a850a8519864a771a491847183954387a184a174a1748193814381a08190818031) = box17503_2_gram405_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x9076708387539762605297a175a192a16571a271a2517251703153a85198729661947183954397a187a175a154a192a193814381a371a94191a851a850a8519864a771a491847183954387a184a174a1748193814381a08190818031 box17503_2_gram405_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x9076708387539762605297a175a192a16571a271a2517251703153a85198729661947183954397a187a175a154a192a193814381a371a94191a851a850a8519864a771a491847183954387a1 box17503_2_gram405_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x9076708387539762605297a175a192a16571a271a2517251703153a85198729661947183954397a187a175a154a192a193814381a371a94191a851a8 box17503_2_gram405_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x9076708387539762605297a175a192a16571a271a2517251703153a85198729661947183954397a187a175a1 box17503_2_gram405_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x9076708387539762605297a175a192a16571a271a2517251703153a8 box17503_2_gram405_run32_eq (box17503_2_gram405_run40_eq)))))

def box17503_2_gram405 : Tree 11 := .close 46 0x9076708387539762605297a175a192a16571a271a2517251703153a85198729661947183954397a187a175a154a192a193814381a371a94191a851a850a8519864a771a491847183954387a184a174a1748193814381a08190818031
private theorem box17503_2_gram405_checked : box17503_2_gram405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram403_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram405_run (by decide +kernel)

def box17503_2_gram403 : Tree 11 := .split 16 0x53a8a3857483504354a190a14381a94191a851a891a451a487a184a1a381a081 1 8 (133067410655974) box17503_2_gram404 box17503_2_gram405
private theorem box17503_2_gram403_checked : box17503_2_gram403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram399_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram403_run box17503_2_gram403_left_eq box17503_2_gram403_right_eq box17503_2_gram404_checked box17503_2_gram405_checked

def box17503_2_gram399 : Tree 11 := .split 7 0x53a8a3859083938175a891a851a8 1 10 (105126949014548) box17503_2_gram400 box17503_2_gram403
private theorem box17503_2_gram399_checked : box17503_2_gram399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram395_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram399_run box17503_2_gram399_left_eq box17503_2_gram399_right_eq box17503_2_gram400_checked box17503_2_gram403_checked

def box17503_2_gram395 : Tree 11 := .split 4 0x4031438184a18031 8 10 (-156772880508143) box17503_2_gram396 box17503_2_gram399
private theorem box17503_2_gram395_checked : box17503_2_gram395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram393_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram395_run box17503_2_gram395_left_eq box17503_2_gram395_right_eq box17503_2_gram396_checked box17503_2_gram399_checked

def box17503_2_gram393 : Tree 11 := .split 0 0x0 1 8 (120579426961502) box17503_2_gram394 box17503_2_gram395
private theorem box17503_2_gram393_checked : box17503_2_gram393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram387_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram393_run box17503_2_gram393_left_eq box17503_2_gram393_right_eq box17503_2_gram394_checked box17503_2_gram395_checked

def box17503_2_gram387 : Tree 11 := .split 2 0x84a1a371 8 10 (-169684363381541) box17503_2_gram388 box17503_2_gram393
private theorem box17503_2_gram387_checked : box17503_2_gram387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram386_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram387_run box17503_2_gram387_left_eq box17503_2_gram387_right_eq box17503_2_gram388_checked box17503_2_gram393_checked

private def box17503_2_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram386_right.bind (run row17503Orientation.signs 2 0x91a484a1))).map Grid.toRows)
private def box17503_2_gram406_run0 : Option (Grid 11) := box17503_2_gram406_run0Rows.map Grid.ofRows
private theorem box17503_2_gram406_run0_eq : (box17503_2_gram386_right.bind (run row17503Orientation.signs 2 0x91a484a1)) = box17503_2_gram406_run0 := by decide +kernel

private theorem box17503_2_gram406_run : box17503_2_gram386_right.bind (run row17503Orientation.signs 2 0x91a484a1) = box17503_2_gram406_run0 :=
  box17503_2_gram406_run0_eq

private def box17503_2_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram406_run0 0 0 8 10 (-169684363381541) false).map Grid.toRows)
private def box17503_2_gram406_left : Option (Grid 11) := box17503_2_gram406_leftRows.map Grid.ofRows
private theorem box17503_2_gram406_left_eq : splitChild? row17503Orientation.signs box17503_2_gram406_run0 0 0 8 10 (-169684363381541) false = box17503_2_gram406_left := by decide +kernel

private def box17503_2_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram406_run0 0 0 8 10 (-169684363381541) true).map Grid.toRows)
private def box17503_2_gram406_right : Option (Grid 11) := box17503_2_gram406_rightRows.map Grid.ofRows
private theorem box17503_2_gram406_right_eq : splitChild? row17503Orientation.signs box17503_2_gram406_run0 0 0 8 10 (-169684363381541) true = box17503_2_gram406_right := by decide +kernel

private def box17503_2_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram406_left.bind (run row17503Orientation.signs 7 0x619464a9a941903153a891a8a385))).map Grid.toRows)
private def box17503_2_gram407_run0 : Option (Grid 11) := box17503_2_gram407_run0Rows.map Grid.ofRows
private theorem box17503_2_gram407_run0_eq : (box17503_2_gram406_left.bind (run row17503Orientation.signs 7 0x619464a9a941903153a891a8a385)) = box17503_2_gram407_run0 := by decide +kernel

private theorem box17503_2_gram407_run : box17503_2_gram406_left.bind (run row17503Orientation.signs 7 0x619464a9a941903153a891a8a385) = box17503_2_gram407_run0 :=
  box17503_2_gram407_run0_eq

private def box17503_2_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram407_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram407_left : Option (Grid 11) := box17503_2_gram407_leftRows.map Grid.ofRows
private theorem box17503_2_gram407_left_eq : splitChild? row17503Orientation.signs box17503_2_gram407_run0 0 0 1 8 (120579426961502) false = box17503_2_gram407_left := by decide +kernel

private def box17503_2_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram407_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram407_right : Option (Grid 11) := box17503_2_gram407_rightRows.map Grid.ofRows
private theorem box17503_2_gram407_right_eq : splitChild? row17503Orientation.signs box17503_2_gram407_run0 0 0 1 8 (120579426961502) true = box17503_2_gram407_right := by decide +kernel

private def box17503_2_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram407_left.bind (run row17503Orientation.signs 8 0xa852a271827172616120729692a12180718387a18031))).map Grid.toRows)
private def box17503_2_gram408_run0 : Option (Grid 11) := box17503_2_gram408_run0Rows.map Grid.ofRows
private theorem box17503_2_gram408_run0_eq : (box17503_2_gram407_left.bind (run row17503Orientation.signs 8 0xa852a271827172616120729692a12180718387a18031)) = box17503_2_gram408_run0 := by decide +kernel

private def box17503_2_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram408_run0.bind (run row17503Orientation.signs 3 0xa852a2718271))).map Grid.toRows)
private def box17503_2_gram408_run8 : Option (Grid 11) := box17503_2_gram408_run8Rows.map Grid.ofRows
private theorem box17503_2_gram408_run8_eq : (box17503_2_gram408_run0.bind (run row17503Orientation.signs 3 0xa852a2718271)) = box17503_2_gram408_run8 := by decide +kernel

private theorem box17503_2_gram408_run : box17503_2_gram407_left.bind (run row17503Orientation.signs 11 0xa852a271827172616120729692a12180718387a18031) = box17503_2_gram408_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa852a271827172616120729692a12180718387a18031 box17503_2_gram408_run0_eq (box17503_2_gram408_run8_eq)

def box17503_2_gram408 : Tree 11 := .close 11 0xa852a271827172616120729692a12180718387a18031
private theorem box17503_2_gram408_checked : box17503_2_gram408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram407_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram408_run (by decide +kernel)

private def box17503_2_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram407_right.bind (run row17503Orientation.signs 8 0x9062605292a160a150a1a0819081a6716571803121a081a961a975a891a85198a098a69795a3718387a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_2_gram409_run0 : Option (Grid 11) := box17503_2_gram409_run0Rows.map Grid.ofRows
private theorem box17503_2_gram409_run0_eq : (box17503_2_gram407_right.bind (run row17503Orientation.signs 8 0x9062605292a160a150a1a0819081a6716571803121a081a961a975a891a85198a098a69795a3718387a1a981a3819381a08190818031)) = box17503_2_gram409_run0 := by decide +kernel

private def box17503_2_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram409_run0.bind (run row17503Orientation.signs 8 0x9062605292a160a150a1a0819081a6716571803121a081a961a975a891a85198a098a69795a3))).map Grid.toRows)
private def box17503_2_gram409_run8 : Option (Grid 11) := box17503_2_gram409_run8Rows.map Grid.ofRows
private theorem box17503_2_gram409_run8_eq : (box17503_2_gram409_run0.bind (run row17503Orientation.signs 8 0x9062605292a160a150a1a0819081a6716571803121a081a961a975a891a85198a098a69795a3)) = box17503_2_gram409_run8 := by decide +kernel

private def box17503_2_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram409_run8.bind (run row17503Orientation.signs 8 0x9062605292a160a150a1a0819081a6716571803121a0))).map Grid.toRows)
private def box17503_2_gram409_run16 : Option (Grid 11) := box17503_2_gram409_run16Rows.map Grid.ofRows
private theorem box17503_2_gram409_run16_eq : (box17503_2_gram409_run8.bind (run row17503Orientation.signs 8 0x9062605292a160a150a1a0819081a6716571803121a0)) = box17503_2_gram409_run16 := by decide +kernel

private def box17503_2_gram409_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram409_run16.bind (run row17503Orientation.signs 3 0x9062605292a1))).map Grid.toRows)
private def box17503_2_gram409_run24 : Option (Grid 11) := box17503_2_gram409_run24Rows.map Grid.ofRows
private theorem box17503_2_gram409_run24_eq : (box17503_2_gram409_run16.bind (run row17503Orientation.signs 3 0x9062605292a1)) = box17503_2_gram409_run24 := by decide +kernel

private theorem box17503_2_gram409_run : box17503_2_gram407_right.bind (run row17503Orientation.signs 27 0x9062605292a160a150a1a0819081a6716571803121a081a961a975a891a85198a098a69795a3718387a1a981a3819381a08190818031) = box17503_2_gram409_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9062605292a160a150a1a0819081a6716571803121a081a961a975a891a85198a098a69795a3718387a1a981a3819381a08190818031 box17503_2_gram409_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9062605292a160a150a1a0819081a6716571803121a081a961a975a891a85198a098a69795a3 box17503_2_gram409_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9062605292a160a150a1a0819081a6716571803121a0 box17503_2_gram409_run16_eq (box17503_2_gram409_run24_eq)))

def box17503_2_gram409 : Tree 11 := .close 27 0x9062605292a160a150a1a0819081a6716571803121a081a961a975a891a85198a098a69795a3718387a1a981a3819381a08190818031
private theorem box17503_2_gram409_checked : box17503_2_gram409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram407_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram409_run (by decide +kernel)

def box17503_2_gram407 : Tree 11 := .split 7 0x619464a9a941903153a891a8a385 1 8 (120579426961502) box17503_2_gram408 box17503_2_gram409
private theorem box17503_2_gram407_checked : box17503_2_gram407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram406_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram407_run box17503_2_gram407_left_eq box17503_2_gram407_right_eq box17503_2_gram408_checked box17503_2_gram409_checked

private theorem box17503_2_gram410_run : box17503_2_gram406_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram406_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram406_right

private def box17503_2_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram406_right 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram410_left : Option (Grid 11) := box17503_2_gram410_leftRows.map Grid.ofRows
private theorem box17503_2_gram410_left_eq : splitChild? row17503Orientation.signs box17503_2_gram406_right 0 0 1 8 (120579426961502) false = box17503_2_gram410_left := by decide +kernel

private def box17503_2_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram406_right 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram410_right : Option (Grid 11) := box17503_2_gram410_rightRows.map Grid.ofRows
private theorem box17503_2_gram410_right_eq : splitChild? row17503Orientation.signs box17503_2_gram406_right 0 0 1 8 (120579426961502) true = box17503_2_gram410_right := by decide +kernel

private def box17503_2_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram410_left.bind (run row17503Orientation.signs 8 0x217661946480612091a2869292a172a1218082a5a28582313210218084a1a98140818031))).map Grid.toRows)
private def box17503_2_gram411_run0 : Option (Grid 11) := box17503_2_gram411_run0Rows.map Grid.ofRows
private theorem box17503_2_gram411_run0_eq : (box17503_2_gram410_left.bind (run row17503Orientation.signs 8 0x217661946480612091a2869292a172a1218082a5a28582313210218084a1a98140818031)) = box17503_2_gram411_run0 := by decide +kernel

private def box17503_2_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram411_run0.bind (run row17503Orientation.signs 8 0x217661946480612091a2869292a172a1218082a5))).map Grid.toRows)
private def box17503_2_gram411_run8 : Option (Grid 11) := box17503_2_gram411_run8Rows.map Grid.ofRows
private theorem box17503_2_gram411_run8_eq : (box17503_2_gram411_run0.bind (run row17503Orientation.signs 8 0x217661946480612091a2869292a172a1218082a5)) = box17503_2_gram411_run8 := by decide +kernel

private def box17503_2_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram411_run8.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_2_gram411_run16 : Option (Grid 11) := box17503_2_gram411_run16Rows.map Grid.ofRows
private theorem box17503_2_gram411_run16_eq : (box17503_2_gram411_run8.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_2_gram411_run16 := by decide +kernel

private theorem box17503_2_gram411_run : box17503_2_gram410_left.bind (run row17503Orientation.signs 18 0x217661946480612091a2869292a172a1218082a5a28582313210218084a1a98140818031) = box17503_2_gram411_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x217661946480612091a2869292a172a1218082a5a28582313210218084a1a98140818031 box17503_2_gram411_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x217661946480612091a2869292a172a1218082a5 box17503_2_gram411_run8_eq (box17503_2_gram411_run16_eq))

def box17503_2_gram411 : Tree 11 := .close 18 0x217661946480612091a2869292a172a1218082a5a28582313210218084a1a98140818031
private theorem box17503_2_gram411_checked : box17503_2_gram411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram410_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram411_run (by decide +kernel)

private def box17503_2_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram410_right.bind (run row17503Orientation.signs 8 0x53a8a3859381a37191a87483718387a184a143818031))).map Grid.toRows)
private def box17503_2_gram412_run0 : Option (Grid 11) := box17503_2_gram412_run0Rows.map Grid.ofRows
private theorem box17503_2_gram412_run0_eq : (box17503_2_gram410_right.bind (run row17503Orientation.signs 8 0x53a8a3859381a37191a87483718387a184a143818031)) = box17503_2_gram412_run0 := by decide +kernel

private def box17503_2_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram412_run0.bind (run row17503Orientation.signs 3 0x53a8a3859381))).map Grid.toRows)
private def box17503_2_gram412_run8 : Option (Grid 11) := box17503_2_gram412_run8Rows.map Grid.ofRows
private theorem box17503_2_gram412_run8_eq : (box17503_2_gram412_run0.bind (run row17503Orientation.signs 3 0x53a8a3859381)) = box17503_2_gram412_run8 := by decide +kernel

private theorem box17503_2_gram412_run : box17503_2_gram410_right.bind (run row17503Orientation.signs 11 0x53a8a3859381a37191a87483718387a184a143818031) = box17503_2_gram412_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x53a8a3859381a37191a87483718387a184a143818031 box17503_2_gram412_run0_eq (box17503_2_gram412_run8_eq)

private def box17503_2_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram412_run8 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram412_left : Option (Grid 11) := box17503_2_gram412_leftRows.map Grid.ofRows
private theorem box17503_2_gram412_left_eq : splitChild? row17503Orientation.signs box17503_2_gram412_run8 0 0 1 10 (130949914761344) false = box17503_2_gram412_left := by decide +kernel

private def box17503_2_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram412_run8 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram412_right : Option (Grid 11) := box17503_2_gram412_rightRows.map Grid.ofRows
private theorem box17503_2_gram412_right_eq : splitChild? row17503Orientation.signs box17503_2_gram412_run8 0 0 1 10 (130949914761344) true = box17503_2_gram412_right := by decide +kernel

private def box17503_2_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram412_left.bind (run row17503Orientation.signs 8 0x80646082408186718271726187318721218082a56194a27164a7729671a497a184a174a192a1a941))).map Grid.toRows)
private def box17503_2_gram413_run0 : Option (Grid 11) := box17503_2_gram413_run0Rows.map Grid.ofRows
private theorem box17503_2_gram413_run0_eq : (box17503_2_gram412_left.bind (run row17503Orientation.signs 8 0x80646082408186718271726187318721218082a56194a27164a7729671a497a184a174a192a1a941)) = box17503_2_gram413_run0 := by decide +kernel

private def box17503_2_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram413_run0.bind (run row17503Orientation.signs 8 0x80646082408186718271726187318721218082a56194a271))).map Grid.toRows)
private def box17503_2_gram413_run8 : Option (Grid 11) := box17503_2_gram413_run8Rows.map Grid.ofRows
private theorem box17503_2_gram413_run8_eq : (box17503_2_gram413_run0.bind (run row17503Orientation.signs 8 0x80646082408186718271726187318721218082a56194a271)) = box17503_2_gram413_run8 := by decide +kernel

private def box17503_2_gram413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram413_run8.bind (run row17503Orientation.signs 4 0x8064608240818671))).map Grid.toRows)
private def box17503_2_gram413_run16 : Option (Grid 11) := box17503_2_gram413_run16Rows.map Grid.ofRows
private theorem box17503_2_gram413_run16_eq : (box17503_2_gram413_run8.bind (run row17503Orientation.signs 4 0x8064608240818671)) = box17503_2_gram413_run16 := by decide +kernel

private theorem box17503_2_gram413_run : box17503_2_gram412_left.bind (run row17503Orientation.signs 20 0x80646082408186718271726187318721218082a56194a27164a7729671a497a184a174a192a1a941) = box17503_2_gram413_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x80646082408186718271726187318721218082a56194a27164a7729671a497a184a174a192a1a941 box17503_2_gram413_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x80646082408186718271726187318721218082a56194a271 box17503_2_gram413_run8_eq (box17503_2_gram413_run16_eq))

def box17503_2_gram413 : Tree 11 := .close 20 0x80646082408186718271726187318721218082a56194a27164a7729671a497a184a174a192a1a941
private theorem box17503_2_gram413_checked : box17503_2_gram413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram412_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram413_run (by decide +kernel)

private def box17503_2_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram412_right.bind (run row17503Orientation.signs 8 0xa9212130a210321032a921a9927697a19381a3717251a94175a891a8519891a471a495a3718387a174a1a081a371a941))).map Grid.toRows)
private def box17503_2_gram414_run0 : Option (Grid 11) := box17503_2_gram414_run0Rows.map Grid.ofRows
private theorem box17503_2_gram414_run0_eq : (box17503_2_gram412_right.bind (run row17503Orientation.signs 8 0xa9212130a210321032a921a9927697a19381a3717251a94175a891a8519891a471a495a3718387a174a1a081a371a941)) = box17503_2_gram414_run0 := by decide +kernel

private def box17503_2_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram414_run0.bind (run row17503Orientation.signs 8 0xa9212130a210321032a921a9927697a19381a3717251a94175a891a8519891a4))).map Grid.toRows)
private def box17503_2_gram414_run8 : Option (Grid 11) := box17503_2_gram414_run8Rows.map Grid.ofRows
private theorem box17503_2_gram414_run8_eq : (box17503_2_gram414_run0.bind (run row17503Orientation.signs 8 0xa9212130a210321032a921a9927697a19381a3717251a94175a891a8519891a4)) = box17503_2_gram414_run8 := by decide +kernel

private def box17503_2_gram414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram414_run8.bind (run row17503Orientation.signs 8 0xa9212130a210321032a921a9927697a1))).map Grid.toRows)
private def box17503_2_gram414_run16 : Option (Grid 11) := box17503_2_gram414_run16Rows.map Grid.ofRows
private theorem box17503_2_gram414_run16_eq : (box17503_2_gram414_run8.bind (run row17503Orientation.signs 8 0xa9212130a210321032a921a9927697a1)) = box17503_2_gram414_run16 := by decide +kernel

private theorem box17503_2_gram414_run : box17503_2_gram412_right.bind (run row17503Orientation.signs 24 0xa9212130a210321032a921a9927697a19381a3717251a94175a891a8519891a471a495a3718387a174a1a081a371a941) = box17503_2_gram414_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa9212130a210321032a921a9927697a19381a3717251a94175a891a8519891a471a495a3718387a174a1a081a371a941 box17503_2_gram414_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa9212130a210321032a921a9927697a19381a3717251a94175a891a8519891a4 box17503_2_gram414_run8_eq (box17503_2_gram414_run16_eq))

def box17503_2_gram414 : Tree 11 := .close 24 0xa9212130a210321032a921a9927697a19381a3717251a94175a891a8519891a471a495a3718387a174a1a081a371a941
private theorem box17503_2_gram414_checked : box17503_2_gram414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram412_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram414_run (by decide +kernel)

def box17503_2_gram412 : Tree 11 := .split 11 0x53a8a3859381a37191a87483718387a184a143818031 1 10 (130949914761344) box17503_2_gram413 box17503_2_gram414
private theorem box17503_2_gram412_checked : box17503_2_gram412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram410_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram412_run box17503_2_gram412_left_eq box17503_2_gram412_right_eq box17503_2_gram413_checked box17503_2_gram414_checked

def box17503_2_gram410 : Tree 11 := .split 0 0x0 1 8 (120579426961502) box17503_2_gram411 box17503_2_gram412
private theorem box17503_2_gram410_checked : box17503_2_gram410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram406_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram410_run box17503_2_gram410_left_eq box17503_2_gram410_right_eq box17503_2_gram411_checked box17503_2_gram412_checked

def box17503_2_gram406 : Tree 11 := .split 2 0x91a484a1 8 10 (-169684363381541) box17503_2_gram407 box17503_2_gram410
private theorem box17503_2_gram406_checked : box17503_2_gram406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram386_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram406_run box17503_2_gram406_left_eq box17503_2_gram406_right_eq box17503_2_gram407_checked box17503_2_gram410_checked

def box17503_2_gram386 : Tree 11 := .split 0 0x0 1 10 (118038431887946) box17503_2_gram387 box17503_2_gram406
theorem box17503_2_gram386_checked : box17503_2_gram386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram385_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram386_run box17503_2_gram386_left_eq box17503_2_gram386_right_eq box17503_2_gram387_checked box17503_2_gram406_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
