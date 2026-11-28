module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.Bounds

/-! # Gram checks for row 30493 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_7_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram0_right.bind (run row30493Orientation.signs 5 0xb3613120215398322130))).map Grid.toRows)
private def box30493_7_gram134_run0 : Option (Grid 12) := box30493_7_gram134_run0Rows.map Grid.ofRows
private theorem box30493_7_gram134_run0_eq : (box30493_7_gram0_right.bind (run row30493Orientation.signs 5 0xb3613120215398322130)) = box30493_7_gram134_run0 := by decide +kernel

private theorem box30493_7_gram134_run : box30493_7_gram0_right.bind (run row30493Orientation.signs 5 0xb3613120215398322130) = box30493_7_gram134_run0 :=
  box30493_7_gram134_run0_eq

private def box30493_7_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram134_run0 0 0 3 5 (-81430220119843) false).map Grid.toRows)
private def box30493_7_gram134_left : Option (Grid 12) := box30493_7_gram134_leftRows.map Grid.ofRows
private theorem box30493_7_gram134_left_eq : splitChild? row30493Orientation.signs box30493_7_gram134_run0 0 0 3 5 (-81430220119843) false = box30493_7_gram134_left := by decide +kernel

private def box30493_7_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram134_run0 0 0 3 5 (-81430220119843) true).map Grid.toRows)
private def box30493_7_gram134_right : Option (Grid 12) := box30493_7_gram134_rightRows.map Grid.ofRows
private theorem box30493_7_gram134_right_eq : splitChild? row30493Orientation.signs box30493_7_gram134_run0 0 0 3 5 (-81430220119843) true = box30493_7_gram134_right := by decide +kernel

private def box30493_7_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram134_left.bind (run row30493Orientation.signs 32 0xb371b361b160712061b771b6b075b1a4b054a1b3635270325471b371a3417631b16071203120b59674b5b975b475b0753265b1a4a154b054b06343926072756253626352703250325471763174507120b59674b5b975b475326542537153749243927562536263527032503295715061973176315431923142314031745074307120312043103265549343927192b07253626352615291327032503243913251423140315321502131203265916521535362635295323251))).map Grid.toRows)
private def box30493_7_gram135_run0 : Option (Grid 12) := box30493_7_gram135_run0Rows.map Grid.ofRows
private theorem box30493_7_gram135_run0_eq : (box30493_7_gram134_left.bind (run row30493Orientation.signs 32 0xb371b361b160712061b771b6b075b1a4b054a1b3635270325471b371a3417631b16071203120b59674b5b975b475b0753265b1a4a154b054b06343926072756253626352703250325471763174507120b59674b5b975b475326542537153749243927562536263527032503295715061973176315431923142314031745074307120312043103265549343927192b07253626352615291327032503243913251423140315321502131203265916521535362635295323251)) = box30493_7_gram135_run0 := by decide +kernel

private def box30493_7_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram135_run0.bind (run row30493Orientation.signs 32 0xb371b361b160712061b771b6b075b1a4b054a1b3635270325471b371a3417631b16071203120b59674b5b975b475b0753265b1a4a154b054b06343926072756253626352703250325471763174507120b59674b5b975b4753265425371537492439275625362635270325032957150619731763154319231))).map Grid.toRows)
private def box30493_7_gram135_run32 : Option (Grid 12) := box30493_7_gram135_run32Rows.map Grid.ofRows
private theorem box30493_7_gram135_run32_eq : (box30493_7_gram135_run0.bind (run row30493Orientation.signs 32 0xb371b361b160712061b771b6b075b1a4b054a1b3635270325471b371a3417631b16071203120b59674b5b975b475b0753265b1a4a154b054b06343926072756253626352703250325471763174507120b59674b5b975b4753265425371537492439275625362635270325032957150619731763154319231)) = box30493_7_gram135_run32 := by decide +kernel

private def box30493_7_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram135_run32.bind (run row30493Orientation.signs 28 0xb371b361b160712061b771b6b075b1a4b054a1b3635270325471b371a3417631b16071203120b59674b5b975b475b0753265b1a4a154b054))).map Grid.toRows)
private def box30493_7_gram135_run64 : Option (Grid 12) := box30493_7_gram135_run64Rows.map Grid.ofRows
private theorem box30493_7_gram135_run64_eq : (box30493_7_gram135_run32.bind (run row30493Orientation.signs 28 0xb371b361b160712061b771b6b075b1a4b054a1b3635270325471b371a3417631b16071203120b59674b5b975b475b0753265b1a4a154b054)) = box30493_7_gram135_run64 := by decide +kernel

private theorem box30493_7_gram135_run : box30493_7_gram134_left.bind (run row30493Orientation.signs 92 0xb371b361b160712061b771b6b075b1a4b054a1b3635270325471b371a3417631b16071203120b59674b5b975b475b0753265b1a4a154b054b06343926072756253626352703250325471763174507120b59674b5b975b475326542537153749243927562536263527032503295715061973176315431923142314031745074307120312043103265549343927192b07253626352615291327032503243913251423140315321502131203265916521535362635295323251) = box30493_7_gram135_run64 :=
  run_from_eq row30493Orientation.signs 32 60 0xb371b361b160712061b771b6b075b1a4b054a1b3635270325471b371a3417631b16071203120b59674b5b975b475b0753265b1a4a154b054b06343926072756253626352703250325471763174507120b59674b5b975b475326542537153749243927562536263527032503295715061973176315431923142314031745074307120312043103265549343927192b07253626352615291327032503243913251423140315321502131203265916521535362635295323251 box30493_7_gram135_run0_eq (run_from_eq row30493Orientation.signs 32 28 0xb371b361b160712061b771b6b075b1a4b054a1b3635270325471b371a3417631b16071203120b59674b5b975b475b0753265b1a4a154b054b06343926072756253626352703250325471763174507120b59674b5b975b4753265425371537492439275625362635270325032957150619731763154319231 box30493_7_gram135_run32_eq (box30493_7_gram135_run64_eq))

def box30493_7_gram135 : Tree 12 := .close 92 0xb371b361b160712061b771b6b075b1a4b054a1b3635270325471b371a3417631b16071203120b59674b5b975b475b0753265b1a4a154b054b06343926072756253626352703250325471763174507120b59674b5b975b475326542537153749243927562536263527032503295715061973176315431923142314031745074307120312043103265549343927192b07253626352615291327032503243913251423140315321502131203265916521535362635295323251
private theorem box30493_7_gram135_checked : box30493_7_gram135.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram134_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram135_run (by decide +kernel)

private theorem box30493_7_gram136_run : box30493_7_gram134_right.bind (run row30493Orientation.signs 0 0x0) = box30493_7_gram134_right :=
  run_from_zero row30493Orientation.signs 0 box30493_7_gram134_right

private def box30493_7_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram134_right 0 0 2 3 (144509539697793) false).map Grid.toRows)
private def box30493_7_gram136_left : Option (Grid 12) := box30493_7_gram136_leftRows.map Grid.ofRows
private theorem box30493_7_gram136_left_eq : splitChild? row30493Orientation.signs box30493_7_gram134_right 0 0 2 3 (144509539697793) false = box30493_7_gram136_left := by decide +kernel

private def box30493_7_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram134_right 0 0 2 3 (144509539697793) true).map Grid.toRows)
private def box30493_7_gram136_right : Option (Grid 12) := box30493_7_gram136_rightRows.map Grid.ofRows
private theorem box30493_7_gram136_right_eq : splitChild? row30493Orientation.signs box30493_7_gram134_right 0 0 2 3 (144509539697793) true = box30493_7_gram136_right := by decide +kernel

private def box30493_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram136_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_7_gram137_run0 : Option (Grid 12) := box30493_7_gram137_run0Rows.map Grid.ofRows
private theorem box30493_7_gram137_run0_eq : (box30493_7_gram136_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_7_gram137_run0 := by decide +kernel

private theorem box30493_7_gram137_run : box30493_7_gram136_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_7_gram137_run0 :=
  box30493_7_gram137_run0_eq

private def box30493_7_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram137_run0 0 0 3 5 (-51288410796312) false).map Grid.toRows)
private def box30493_7_gram137_left : Option (Grid 12) := box30493_7_gram137_leftRows.map Grid.ofRows
private theorem box30493_7_gram137_left_eq : splitChild? row30493Orientation.signs box30493_7_gram137_run0 0 0 3 5 (-51288410796312) false = box30493_7_gram137_left := by decide +kernel

private def box30493_7_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram137_run0 0 0 3 5 (-51288410796312) true).map Grid.toRows)
private def box30493_7_gram137_right : Option (Grid 12) := box30493_7_gram137_rightRows.map Grid.ofRows
private theorem box30493_7_gram137_right_eq : splitChild? row30493Orientation.signs box30493_7_gram137_run0 0 0 3 5 (-51288410796312) true = box30493_7_gram137_right := by decide +kernel

private def box30493_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram137_left.bind (run row30493Orientation.signs 4 0x40313120b3752153))).map Grid.toRows)
private def box30493_7_gram138_run0 : Option (Grid 12) := box30493_7_gram138_run0Rows.map Grid.ofRows
private theorem box30493_7_gram138_run0_eq : (box30493_7_gram137_left.bind (run row30493Orientation.signs 4 0x40313120b3752153)) = box30493_7_gram138_run0 := by decide +kernel

private theorem box30493_7_gram138_run : box30493_7_gram137_left.bind (run row30493Orientation.signs 4 0x40313120b3752153) = box30493_7_gram138_run0 :=
  box30493_7_gram138_run0_eq

private def box30493_7_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram138_run0 0 0 2 3 (129227262815585) false).map Grid.toRows)
private def box30493_7_gram138_left : Option (Grid 12) := box30493_7_gram138_leftRows.map Grid.ofRows
private theorem box30493_7_gram138_left_eq : splitChild? row30493Orientation.signs box30493_7_gram138_run0 0 0 2 3 (129227262815585) false = box30493_7_gram138_left := by decide +kernel

private def box30493_7_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram138_run0 0 0 2 3 (129227262815585) true).map Grid.toRows)
private def box30493_7_gram138_right : Option (Grid 12) := box30493_7_gram138_rightRows.map Grid.ofRows
private theorem box30493_7_gram138_right_eq : splitChild? row30493Orientation.signs box30493_7_gram138_run0 0 0 2 3 (129227262815585) true = box30493_7_gram138_right := by decide +kernel

private def box30493_7_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram138_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_7_gram139_run0 : Option (Grid 12) := box30493_7_gram139_run0Rows.map Grid.ofRows
private theorem box30493_7_gram139_run0_eq : (box30493_7_gram138_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_7_gram139_run0 := by decide +kernel

private theorem box30493_7_gram139_run : box30493_7_gram138_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_7_gram139_run0 :=
  box30493_7_gram139_run0_eq

private def box30493_7_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram139_run0 0 0 3 5 (-66359315458078) false).map Grid.toRows)
private def box30493_7_gram139_left : Option (Grid 12) := box30493_7_gram139_leftRows.map Grid.ofRows
private theorem box30493_7_gram139_left_eq : splitChild? row30493Orientation.signs box30493_7_gram139_run0 0 0 3 5 (-66359315458078) false = box30493_7_gram139_left := by decide +kernel

private def box30493_7_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram139_run0 0 0 3 5 (-66359315458078) true).map Grid.toRows)
private def box30493_7_gram139_right : Option (Grid 12) := box30493_7_gram139_rightRows.map Grid.ofRows
private theorem box30493_7_gram139_right_eq : splitChild? row30493Orientation.signs box30493_7_gram139_run0 0 0 3 5 (-66359315458078) true = box30493_7_gram139_right := by decide +kernel

private def box30493_7_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram139_left.bind (run row30493Orientation.signs 32 0xb475817374927450543142315496b375749397838753439287627562763142316410431098536153607295714031712031208653765371532153635295325032))).map Grid.toRows)
private def box30493_7_gram140_run0 : Option (Grid 12) := box30493_7_gram140_run0Rows.map Grid.ofRows
private theorem box30493_7_gram140_run0_eq : (box30493_7_gram139_left.bind (run row30493Orientation.signs 32 0xb475817374927450543142315496b375749397838753439287627562763142316410431098536153607295714031712031208653765371532153635295325032)) = box30493_7_gram140_run0 := by decide +kernel

private theorem box30493_7_gram140_run : box30493_7_gram139_left.bind (run row30493Orientation.signs 32 0xb475817374927450543142315496b375749397838753439287627562763142316410431098536153607295714031712031208653765371532153635295325032) = box30493_7_gram140_run0 :=
  box30493_7_gram140_run0_eq

private def box30493_7_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram140_run0 0 0 2 3 (121586124374481) false).map Grid.toRows)
private def box30493_7_gram140_left : Option (Grid 12) := box30493_7_gram140_leftRows.map Grid.ofRows
private theorem box30493_7_gram140_left_eq : splitChild? row30493Orientation.signs box30493_7_gram140_run0 0 0 2 3 (121586124374481) false = box30493_7_gram140_left := by decide +kernel

private def box30493_7_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram140_run0 0 0 2 3 (121586124374481) true).map Grid.toRows)
private def box30493_7_gram140_right : Option (Grid 12) := box30493_7_gram140_rightRows.map Grid.ofRows
private theorem box30493_7_gram140_right_eq : splitChild? row30493Orientation.signs box30493_7_gram140_run0 0 0 2 3 (121586124374481) true = box30493_7_gram140_right := by decide +kernel

private def box30493_7_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram140_left.bind (run row30493Orientation.signs 17 0x84bab475b8537492543142317450b375507343927562763242314392635270325032))).map Grid.toRows)
private def box30493_7_gram141_run0 : Option (Grid 12) := box30493_7_gram141_run0Rows.map Grid.ofRows
private theorem box30493_7_gram141_run0_eq : (box30493_7_gram140_left.bind (run row30493Orientation.signs 17 0x84bab475b8537492543142317450b375507343927562763242314392635270325032)) = box30493_7_gram141_run0 := by decide +kernel

private theorem box30493_7_gram141_run : box30493_7_gram140_left.bind (run row30493Orientation.signs 17 0x84bab475b8537492543142317450b375507343927562763242314392635270325032) = box30493_7_gram141_run0 :=
  box30493_7_gram141_run0_eq

private def box30493_7_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram141_run0 0 0 3 5 (-73894767788961) false).map Grid.toRows)
private def box30493_7_gram141_left : Option (Grid 12) := box30493_7_gram141_leftRows.map Grid.ofRows
private theorem box30493_7_gram141_left_eq : splitChild? row30493Orientation.signs box30493_7_gram141_run0 0 0 3 5 (-73894767788961) false = box30493_7_gram141_left := by decide +kernel

private def box30493_7_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram141_run0 0 0 3 5 (-73894767788961) true).map Grid.toRows)
private def box30493_7_gram141_right : Option (Grid 12) := box30493_7_gram141_rightRows.map Grid.ofRows
private theorem box30493_7_gram141_right_eq : splitChild? row30493Orientation.signs box30493_7_gram141_run0 0 0 3 5 (-73894767788961) true = box30493_7_gram141_right := by decide +kernel

private def box30493_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram141_left.bind (run row30493Orientation.signs 32 0x81baa1b771b6b1a4a1b3a783b163b85387538153615375627632a3b1872071203120b410a3b8b375b075b1a4a1848073b563b163b85381536153215363525032))).map Grid.toRows)
private def box30493_7_gram142_run0 : Option (Grid 12) := box30493_7_gram142_run0Rows.map Grid.ofRows
private theorem box30493_7_gram142_run0_eq : (box30493_7_gram141_left.bind (run row30493Orientation.signs 32 0x81baa1b771b6b1a4a1b3a783b163b85387538153615375627632a3b1872071203120b410a3b8b375b075b1a4a1848073b563b163b85381536153215363525032)) = box30493_7_gram142_run0 := by decide +kernel

private theorem box30493_7_gram142_run : box30493_7_gram141_left.bind (run row30493Orientation.signs 32 0x81baa1b771b6b1a4a1b3a783b163b85387538153615375627632a3b1872071203120b410a3b8b375b075b1a4a1848073b563b163b85381536153215363525032) = box30493_7_gram142_run0 :=
  box30493_7_gram142_run0_eq

def box30493_7_gram142 : Tree 12 := .close 32 0x81baa1b771b6b1a4a1b3a783b163b85387538153615375627632a3b1872071203120b410a3b8b375b075b1a4a1848073b563b163b85381536153215363525032
private theorem box30493_7_gram142_checked : box30493_7_gram142.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram141_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram142_run (by decide +kernel)

private def box30493_7_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram141_right.bind (run row30493Orientation.signs 28 0x81baa1b771b5b1a4a1b3a783b563b163b85381536153a3b171203120b410a3b8b375b075b1a4a184b1638753815361532153635275325032))).map Grid.toRows)
private def box30493_7_gram143_run0 : Option (Grid 12) := box30493_7_gram143_run0Rows.map Grid.ofRows
private theorem box30493_7_gram143_run0_eq : (box30493_7_gram141_right.bind (run row30493Orientation.signs 28 0x81baa1b771b5b1a4a1b3a783b563b163b85381536153a3b171203120b410a3b8b375b075b1a4a184b1638753815361532153635275325032)) = box30493_7_gram143_run0 := by decide +kernel

private theorem box30493_7_gram143_run : box30493_7_gram141_right.bind (run row30493Orientation.signs 28 0x81baa1b771b5b1a4a1b3a783b563b163b85381536153a3b171203120b410a3b8b375b075b1a4a184b1638753815361532153635275325032) = box30493_7_gram143_run0 :=
  box30493_7_gram143_run0_eq

def box30493_7_gram143 : Tree 12 := .close 28 0x81baa1b771b5b1a4a1b3a783b563b163b85381536153a3b171203120b410a3b8b375b075b1a4a184b1638753815361532153635275325032
private theorem box30493_7_gram143_checked : box30493_7_gram143.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram141_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram143_run (by decide +kernel)

def box30493_7_gram141 : Tree 12 := .split 17 0x84bab475b8537492543142317450b375507343927562763242314392635270325032 3 5 (-73894767788961) box30493_7_gram142 box30493_7_gram143
private theorem box30493_7_gram141_checked : box30493_7_gram141.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram140_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram141_run box30493_7_gram141_left_eq box30493_7_gram141_right_eq box30493_7_gram142_checked box30493_7_gram143_checked

private def box30493_7_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram140_right.bind (run row30493Orientation.signs 32 0x31b6b375b1a4a1b3b563b163615375627632a3413120b410b375b075b1a4a184b563b163b063506381536153215384924392607275626352983276327032503276314231213031204210))).map Grid.toRows)
private def box30493_7_gram144_run0 : Option (Grid 12) := box30493_7_gram144_run0Rows.map Grid.ofRows
private theorem box30493_7_gram144_run0_eq : (box30493_7_gram140_right.bind (run row30493Orientation.signs 32 0x31b6b375b1a4a1b3b563b163615375627632a3413120b410b375b075b1a4a184b563b163b063506381536153215384924392607275626352983276327032503276314231213031204210)) = box30493_7_gram144_run0 := by decide +kernel

private def box30493_7_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram144_run0.bind (run row30493Orientation.signs 5 0x31b6b375b1a4a1b3b563))).map Grid.toRows)
private def box30493_7_gram144_run32 : Option (Grid 12) := box30493_7_gram144_run32Rows.map Grid.ofRows
private theorem box30493_7_gram144_run32_eq : (box30493_7_gram144_run0.bind (run row30493Orientation.signs 5 0x31b6b375b1a4a1b3b563)) = box30493_7_gram144_run32 := by decide +kernel

private theorem box30493_7_gram144_run : box30493_7_gram140_right.bind (run row30493Orientation.signs 37 0x31b6b375b1a4a1b3b563b163615375627632a3413120b410b375b075b1a4a184b563b163b063506381536153215384924392607275626352983276327032503276314231213031204210) = box30493_7_gram144_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x31b6b375b1a4a1b3b563b163615375627632a3413120b410b375b075b1a4a184b563b163b063506381536153215384924392607275626352983276327032503276314231213031204210 box30493_7_gram144_run0_eq (box30493_7_gram144_run32_eq)

def box30493_7_gram144 : Tree 12 := .close 37 0x31b6b375b1a4a1b3b563b163615375627632a3413120b410b375b075b1a4a184b563b163b063506381536153215384924392607275626352983276327032503276314231213031204210
private theorem box30493_7_gram144_checked : box30493_7_gram144.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram140_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram144_run (by decide +kernel)

def box30493_7_gram140 : Tree 12 := .split 32 0xb475817374927450543142315496b375749397838753439287627562763142316410431098536153607295714031712031208653765371532153635295325032 2 3 (121586124374481) box30493_7_gram141 box30493_7_gram144
private theorem box30493_7_gram140_checked : box30493_7_gram140.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram139_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram140_run box30493_7_gram140_left_eq box30493_7_gram140_right_eq box30493_7_gram141_checked box30493_7_gram144_checked

private def box30493_7_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram139_right.bind (run row30493Orientation.signs 8 0x54818153849242108163865342536352))).map Grid.toRows)
private def box30493_7_gram145_run0 : Option (Grid 12) := box30493_7_gram145_run0Rows.map Grid.ofRows
private theorem box30493_7_gram145_run0_eq : (box30493_7_gram139_right.bind (run row30493Orientation.signs 8 0x54818153849242108163865342536352)) = box30493_7_gram145_run0 := by decide +kernel

private theorem box30493_7_gram145_run : box30493_7_gram139_right.bind (run row30493Orientation.signs 8 0x54818153849242108163865342536352) = box30493_7_gram145_run0 :=
  box30493_7_gram145_run0_eq

private def box30493_7_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram145_run0 0 0 2 3 (121586124374481) false).map Grid.toRows)
private def box30493_7_gram145_left : Option (Grid 12) := box30493_7_gram145_leftRows.map Grid.ofRows
private theorem box30493_7_gram145_left_eq : splitChild? row30493Orientation.signs box30493_7_gram145_run0 0 0 2 3 (121586124374481) false = box30493_7_gram145_left := by decide +kernel

private def box30493_7_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram145_run0 0 0 2 3 (121586124374481) true).map Grid.toRows)
private def box30493_7_gram145_right : Option (Grid 12) := box30493_7_gram145_rightRows.map Grid.ofRows
private theorem box30493_7_gram145_right_eq : splitChild? row30493Orientation.signs box30493_7_gram145_run0 0 0 2 3 (121586124374481) true = box30493_7_gram145_right := by decide +kernel

private def box30493_7_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram145_left.bind (run row30493Orientation.signs 32 0x917661757165917461b397839863756276b174b163b1b471b37174b571b5b1a4a1b3b43154317450872074bab1a4a184a7b3749397838073b4538492438254314210a3b8b85387538253b15343828751405171204210b3758265865376537153615321536352753270325032))).map Grid.toRows)
private def box30493_7_gram146_run0 : Option (Grid 12) := box30493_7_gram146_run0Rows.map Grid.ofRows
private theorem box30493_7_gram146_run0_eq : (box30493_7_gram145_left.bind (run row30493Orientation.signs 32 0x917661757165917461b397839863756276b174b163b1b471b37174b571b5b1a4a1b3b43154317450872074bab1a4a184a7b3749397838073b4538492438254314210a3b8b85387538253b15343828751405171204210b3758265865376537153615321536352753270325032)) = box30493_7_gram146_run0 := by decide +kernel

private def box30493_7_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram146_run0.bind (run row30493Orientation.signs 22 0x917661757165917461b397839863756276b174b163b1b471b37174b571b5b1a4a1b3b43154317450872074ba))).map Grid.toRows)
private def box30493_7_gram146_run32 : Option (Grid 12) := box30493_7_gram146_run32Rows.map Grid.ofRows
private theorem box30493_7_gram146_run32_eq : (box30493_7_gram146_run0.bind (run row30493Orientation.signs 22 0x917661757165917461b397839863756276b174b163b1b471b37174b571b5b1a4a1b3b43154317450872074ba)) = box30493_7_gram146_run32 := by decide +kernel

private theorem box30493_7_gram146_run : box30493_7_gram145_left.bind (run row30493Orientation.signs 54 0x917661757165917461b397839863756276b174b163b1b471b37174b571b5b1a4a1b3b43154317450872074bab1a4a184a7b3749397838073b4538492438254314210a3b8b85387538253b15343828751405171204210b3758265865376537153615321536352753270325032) = box30493_7_gram146_run32 :=
  run_from_eq row30493Orientation.signs 32 22 0x917661757165917461b397839863756276b174b163b1b471b37174b571b5b1a4a1b3b43154317450872074bab1a4a184a7b3749397838073b4538492438254314210a3b8b85387538253b15343828751405171204210b3758265865376537153615321536352753270325032 box30493_7_gram146_run0_eq (box30493_7_gram146_run32_eq)

def box30493_7_gram146 : Tree 12 := .close 54 0x917661757165917461b397839863756276b174b163b1b471b37174b571b5b1a4a1b3b43154317450872074bab1a4a184a7b3749397838073b4538492438254314210a3b8b85387538253b15343828751405171204210b3758265865376537153615321536352753270325032
private theorem box30493_7_gram146_checked : box30493_7_gram146.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram145_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram146_run (by decide +kernel)

private def box30493_7_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram145_right.bind (run row30493Orientation.signs 32 0x653263b1b37171b5b1a4a1b3b43171204310a3b8b1a4a184b163b853b453815361532153849243825431312043104210b3752153635298327532703240313120))).map Grid.toRows)
private def box30493_7_gram147_run0 : Option (Grid 12) := box30493_7_gram147_run0Rows.map Grid.ofRows
private theorem box30493_7_gram147_run0_eq : (box30493_7_gram145_right.bind (run row30493Orientation.signs 32 0x653263b1b37171b5b1a4a1b3b43171204310a3b8b1a4a184b163b853b453815361532153849243825431312043104210b3752153635298327532703240313120)) = box30493_7_gram147_run0 := by decide +kernel

private theorem box30493_7_gram147_run : box30493_7_gram145_right.bind (run row30493Orientation.signs 32 0x653263b1b37171b5b1a4a1b3b43171204310a3b8b1a4a184b163b853b453815361532153849243825431312043104210b3752153635298327532703240313120) = box30493_7_gram147_run0 :=
  box30493_7_gram147_run0_eq

def box30493_7_gram147 : Tree 12 := .close 32 0x653263b1b37171b5b1a4a1b3b43171204310a3b8b1a4a184b163b853b453815361532153849243825431312043104210b3752153635298327532703240313120
private theorem box30493_7_gram147_checked : box30493_7_gram147.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram145_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram147_run (by decide +kernel)

def box30493_7_gram145 : Tree 12 := .split 8 0x54818153849242108163865342536352 2 3 (121586124374481) box30493_7_gram146 box30493_7_gram147
private theorem box30493_7_gram145_checked : box30493_7_gram145.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram139_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram145_run box30493_7_gram145_left_eq box30493_7_gram145_right_eq box30493_7_gram146_checked box30493_7_gram147_checked

def box30493_7_gram139 : Tree 12 := .split 1 0x7032 3 5 (-66359315458078) box30493_7_gram140 box30493_7_gram145
private theorem box30493_7_gram139_checked : box30493_7_gram139.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram138_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram139_run box30493_7_gram139_left_eq box30493_7_gram139_right_eq box30493_7_gram140_checked box30493_7_gram145_checked

private def box30493_7_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram138_right.bind (run row30493Orientation.signs 32 0x653263b1b37171b5b1a4b163b4314310b375b1a4a184b163b4538153615384924382756276315431923142319130712031204310421082655493816386532153907263529832863295327032403121303120))).map Grid.toRows)
private def box30493_7_gram148_run0 : Option (Grid 12) := box30493_7_gram148_run0Rows.map Grid.ofRows
private theorem box30493_7_gram148_run0_eq : (box30493_7_gram138_right.bind (run row30493Orientation.signs 32 0x653263b1b37171b5b1a4b163b4314310b375b1a4a184b163b4538153615384924382756276315431923142319130712031204310421082655493816386532153907263529832863295327032403121303120)) = box30493_7_gram148_run0 := by decide +kernel

private def box30493_7_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram148_run0.bind (run row30493Orientation.signs 9 0x653263b1b37171b5b1a4b163b4314310b375))).map Grid.toRows)
private def box30493_7_gram148_run32 : Option (Grid 12) := box30493_7_gram148_run32Rows.map Grid.ofRows
private theorem box30493_7_gram148_run32_eq : (box30493_7_gram148_run0.bind (run row30493Orientation.signs 9 0x653263b1b37171b5b1a4b163b4314310b375)) = box30493_7_gram148_run32 := by decide +kernel

private theorem box30493_7_gram148_run : box30493_7_gram138_right.bind (run row30493Orientation.signs 41 0x653263b1b37171b5b1a4b163b4314310b375b1a4a184b163b4538153615384924382756276315431923142319130712031204310421082655493816386532153907263529832863295327032403121303120) = box30493_7_gram148_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x653263b1b37171b5b1a4b163b4314310b375b1a4a184b163b4538153615384924382756276315431923142319130712031204310421082655493816386532153907263529832863295327032403121303120 box30493_7_gram148_run0_eq (box30493_7_gram148_run32_eq)

def box30493_7_gram148 : Tree 12 := .close 41 0x653263b1b37171b5b1a4b163b4314310b375b1a4a184b163b4538153615384924382756276315431923142319130712031204310421082655493816386532153907263529832863295327032403121303120
private theorem box30493_7_gram148_checked : box30493_7_gram148.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram138_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram148_run (by decide +kernel)

def box30493_7_gram138 : Tree 12 := .split 4 0x40313120b3752153 2 3 (129227262815585) box30493_7_gram139 box30493_7_gram148
private theorem box30493_7_gram138_checked : box30493_7_gram138.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram137_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram138_run box30493_7_gram138_left_eq box30493_7_gram138_right_eq box30493_7_gram139_checked box30493_7_gram148_checked

private def box30493_7_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram137_right.bind (run row30493Orientation.signs 1 0x5073))).map Grid.toRows)
private def box30493_7_gram149_run0 : Option (Grid 12) := box30493_7_gram149_run0Rows.map Grid.ofRows
private theorem box30493_7_gram149_run0_eq : (box30493_7_gram137_right.bind (run row30493Orientation.signs 1 0x5073)) = box30493_7_gram149_run0 := by decide +kernel

private theorem box30493_7_gram149_run : box30493_7_gram137_right.bind (run row30493Orientation.signs 1 0x5073) = box30493_7_gram149_run0 :=
  box30493_7_gram149_run0_eq

private def box30493_7_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram149_run0 0 0 2 3 (129227262815585) false).map Grid.toRows)
private def box30493_7_gram149_left : Option (Grid 12) := box30493_7_gram149_leftRows.map Grid.ofRows
private theorem box30493_7_gram149_left_eq : splitChild? row30493Orientation.signs box30493_7_gram149_run0 0 0 2 3 (129227262815585) false = box30493_7_gram149_left := by decide +kernel

private def box30493_7_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram149_run0 0 0 2 3 (129227262815585) true).map Grid.toRows)
private def box30493_7_gram149_right : Option (Grid 12) := box30493_7_gram149_rightRows.map Grid.ofRows
private theorem box30493_7_gram149_right_eq : splitChild? row30493Orientation.signs box30493_7_gram149_run0 0 0 2 3 (129227262815585) true = box30493_7_gram149_right := by decide +kernel

private def box30493_7_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram149_left.bind (run row30493Orientation.signs 11 0x403186b03120a073b072b2534051b375507370325032))).map Grid.toRows)
private def box30493_7_gram150_run0 : Option (Grid 12) := box30493_7_gram150_run0Rows.map Grid.ofRows
private theorem box30493_7_gram150_run0_eq : (box30493_7_gram149_left.bind (run row30493Orientation.signs 11 0x403186b03120a073b072b2534051b375507370325032)) = box30493_7_gram150_run0 := by decide +kernel

private theorem box30493_7_gram150_run : box30493_7_gram149_left.bind (run row30493Orientation.signs 11 0x403186b03120a073b072b2534051b375507370325032) = box30493_7_gram150_run0 :=
  box30493_7_gram150_run0_eq

private def box30493_7_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram150_run0 0 0 3 5 (-36217506134546) false).map Grid.toRows)
private def box30493_7_gram150_left : Option (Grid 12) := box30493_7_gram150_leftRows.map Grid.ofRows
private theorem box30493_7_gram150_left_eq : splitChild? row30493Orientation.signs box30493_7_gram150_run0 0 0 3 5 (-36217506134546) false = box30493_7_gram150_left := by decide +kernel

private def box30493_7_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram150_run0 0 0 3 5 (-36217506134546) true).map Grid.toRows)
private def box30493_7_gram150_right : Option (Grid 12) := box30493_7_gram150_rightRows.map Grid.ofRows
private theorem box30493_7_gram150_right_eq : splitChild? row30493Orientation.signs box30493_7_gram150_run0 0 0 3 5 (-36217506134546) true = box30493_7_gram150_right := by decide +kernel

private def box30493_7_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram150_left.bind (run row30493Orientation.signs 12 0x4210a7b387b3215340313120b37582658653215363527532))).map Grid.toRows)
private def box30493_7_gram151_run0 : Option (Grid 12) := box30493_7_gram151_run0Rows.map Grid.ofRows
private theorem box30493_7_gram151_run0_eq : (box30493_7_gram150_left.bind (run row30493Orientation.signs 12 0x4210a7b387b3215340313120b37582658653215363527532)) = box30493_7_gram151_run0 := by decide +kernel

private theorem box30493_7_gram151_run : box30493_7_gram150_left.bind (run row30493Orientation.signs 12 0x4210a7b387b3215340313120b37582658653215363527532) = box30493_7_gram151_run0 :=
  box30493_7_gram151_run0_eq

private def box30493_7_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram151_run0 0 0 2 3 (121586124374481) false).map Grid.toRows)
private def box30493_7_gram151_left : Option (Grid 12) := box30493_7_gram151_leftRows.map Grid.ofRows
private theorem box30493_7_gram151_left_eq : splitChild? row30493Orientation.signs box30493_7_gram151_run0 0 0 2 3 (121586124374481) false = box30493_7_gram151_left := by decide +kernel

private def box30493_7_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram151_run0 0 0 2 3 (121586124374481) true).map Grid.toRows)
private def box30493_7_gram151_right : Option (Grid 12) := box30493_7_gram151_rightRows.map Grid.ofRows
private theorem box30493_7_gram151_right_eq : splitChild? row30493Orientation.signs box30493_7_gram151_run0 0 0 2 3 (121586124374481) true = box30493_7_gram151_right := by decide +kernel

private def box30493_7_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram151_left.bind (run row30493Orientation.signs 32 0x321021b771b531b5b1a4a1b3b453b153438254314380712031204210a3b840b8a17643b5a7b3b2738073b853b45321538492438240515431a680438087207120312054104210b375b075a0738073875386537653825361532153635260528732753270325032))).map Grid.toRows)
private def box30493_7_gram152_run0 : Option (Grid 12) := box30493_7_gram152_run0Rows.map Grid.ofRows
private theorem box30493_7_gram152_run0_eq : (box30493_7_gram151_left.bind (run row30493Orientation.signs 32 0x321021b771b531b5b1a4a1b3b453b153438254314380712031204210a3b840b8a17643b5a7b3b2738073b853b45321538492438240515431a680438087207120312054104210b375b075a0738073875386537653825361532153635260528732753270325032)) = box30493_7_gram152_run0 := by decide +kernel

private def box30493_7_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram152_run0.bind (run row30493Orientation.signs 19 0x321021b771b531b5b1a4a1b3b453b153438254314380712031204210a3b840b8a17643b5a7b3))).map Grid.toRows)
private def box30493_7_gram152_run32 : Option (Grid 12) := box30493_7_gram152_run32Rows.map Grid.ofRows
private theorem box30493_7_gram152_run32_eq : (box30493_7_gram152_run0.bind (run row30493Orientation.signs 19 0x321021b771b531b5b1a4a1b3b453b153438254314380712031204210a3b840b8a17643b5a7b3)) = box30493_7_gram152_run32 := by decide +kernel

private theorem box30493_7_gram152_run : box30493_7_gram151_left.bind (run row30493Orientation.signs 51 0x321021b771b531b5b1a4a1b3b453b153438254314380712031204210a3b840b8a17643b5a7b3b2738073b853b45321538492438240515431a680438087207120312054104210b375b075a0738073875386537653825361532153635260528732753270325032) = box30493_7_gram152_run32 :=
  run_from_eq row30493Orientation.signs 32 19 0x321021b771b531b5b1a4a1b3b453b153438254314380712031204210a3b840b8a17643b5a7b3b2738073b853b45321538492438240515431a680438087207120312054104210b375b075a0738073875386537653825361532153635260528732753270325032 box30493_7_gram152_run0_eq (box30493_7_gram152_run32_eq)

def box30493_7_gram152 : Tree 12 := .close 51 0x321021b771b531b5b1a4a1b3b453b153438254314380712031204210a3b840b8a17643b5a7b3b2738073b853b45321538492438240515431a680438087207120312054104210b375b075a0738073875386537653825361532153635260528732753270325032
private theorem box30493_7_gram152_checked : box30493_7_gram152.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram151_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram152_run (by decide +kernel)

private def box30493_7_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram151_right.bind (run row30493Orientation.signs 32 0xb1a4b453b1534382421040b8a1b7a19771b591b4b1a4a184a7b3b98397838073b563b853b4538253b15381538492a98243825431872081207120312054104210a2b7b3758265b2738073a2638753865342532153438263529832873275329132703240313120))).map Grid.toRows)
private def box30493_7_gram153_run0 : Option (Grid 12) := box30493_7_gram153_run0Rows.map Grid.ofRows
private theorem box30493_7_gram153_run0_eq : (box30493_7_gram151_right.bind (run row30493Orientation.signs 32 0xb1a4b453b1534382421040b8a1b7a19771b591b4b1a4a184a7b3b98397838073b563b853b4538253b15381538492a98243825431872081207120312054104210a2b7b3758265b2738073a2638753865342532153438263529832873275329132703240313120)) = box30493_7_gram153_run0 := by decide +kernel

private def box30493_7_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram153_run0.bind (run row30493Orientation.signs 19 0xb1a4b453b1534382421040b8a1b7a19771b591b4b1a4a184a7b3b98397838073b563b853b453))).map Grid.toRows)
private def box30493_7_gram153_run32 : Option (Grid 12) := box30493_7_gram153_run32Rows.map Grid.ofRows
private theorem box30493_7_gram153_run32_eq : (box30493_7_gram153_run0.bind (run row30493Orientation.signs 19 0xb1a4b453b1534382421040b8a1b7a19771b591b4b1a4a184a7b3b98397838073b563b853b453)) = box30493_7_gram153_run32 := by decide +kernel

private theorem box30493_7_gram153_run : box30493_7_gram151_right.bind (run row30493Orientation.signs 51 0xb1a4b453b1534382421040b8a1b7a19771b591b4b1a4a184a7b3b98397838073b563b853b4538253b15381538492a98243825431872081207120312054104210a2b7b3758265b2738073a2638753865342532153438263529832873275329132703240313120) = box30493_7_gram153_run32 :=
  run_from_eq row30493Orientation.signs 32 19 0xb1a4b453b1534382421040b8a1b7a19771b591b4b1a4a184a7b3b98397838073b563b853b4538253b15381538492a98243825431872081207120312054104210a2b7b3758265b2738073a2638753865342532153438263529832873275329132703240313120 box30493_7_gram153_run0_eq (box30493_7_gram153_run32_eq)

def box30493_7_gram153 : Tree 12 := .close 51 0xb1a4b453b1534382421040b8a1b7a19771b591b4b1a4a184a7b3b98397838073b563b853b4538253b15381538492a98243825431872081207120312054104210a2b7b3758265b2738073a2638753865342532153438263529832873275329132703240313120
private theorem box30493_7_gram153_checked : box30493_7_gram153.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram151_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram153_run (by decide +kernel)

def box30493_7_gram151 : Tree 12 := .split 12 0x4210a7b387b3215340313120b37582658653215363527532 2 3 (121586124374481) box30493_7_gram152 box30493_7_gram153
private theorem box30493_7_gram151_checked : box30493_7_gram151.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram150_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram151_run box30493_7_gram151_left_eq box30493_7_gram151_right_eq box30493_7_gram152_checked box30493_7_gram153_checked

private def box30493_7_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram150_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b453b153438254313120421040b88265b1a48073215384924382b072873286b0b4802160312054104210a3b840b892b6a1768265a7b387b380b3b983b273b073b953b853b253715361538492b0726052405186b0a6802160712031204210a3b7b375826550739563b06386537653b253425321536352605275325032))).map Grid.toRows)
private def box30493_7_gram154_run0 : Option (Grid 12) := box30493_7_gram154_run0Rows.map Grid.ofRows
private theorem box30493_7_gram154_run0_eq : (box30493_7_gram150_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b453b153438254313120421040b88265b1a48073215384924382b072873286b0b4802160312054104210a3b840b892b6a1768265a7b387b380b3b983b273b073b953b853b253715361538492b0726052405186b0a6802160712031204210a3b7b375826550739563b06386537653b253425321536352605275325032)) = box30493_7_gram154_run0 := by decide +kernel

private def box30493_7_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram154_run0.bind (run row30493Orientation.signs 32 0xb1a4a1b3b453b153438254313120421040b88265b1a48073215384924382b072873286b0b4802160312054104210a3b840b892b6a1768265a7b387b380b3b983))).map Grid.toRows)
private def box30493_7_gram154_run32 : Option (Grid 12) := box30493_7_gram154_run32Rows.map Grid.ofRows
private theorem box30493_7_gram154_run32_eq : (box30493_7_gram154_run0.bind (run row30493Orientation.signs 32 0xb1a4a1b3b453b153438254313120421040b88265b1a48073215384924382b072873286b0b4802160312054104210a3b840b892b6a1768265a7b387b380b3b983)) = box30493_7_gram154_run32 := by decide +kernel

private theorem box30493_7_gram154_run : box30493_7_gram150_right.bind (run row30493Orientation.signs 64 0xb1a4a1b3b453b153438254313120421040b88265b1a48073215384924382b072873286b0b4802160312054104210a3b840b892b6a1768265a7b387b380b3b983b273b073b953b853b253715361538492b0726052405186b0a6802160712031204210a3b7b375826550739563b06386537653b253425321536352605275325032) = box30493_7_gram154_run32 :=
  run_from_eq row30493Orientation.signs 32 32 0xb1a4a1b3b453b153438254313120421040b88265b1a48073215384924382b072873286b0b4802160312054104210a3b840b892b6a1768265a7b387b380b3b983b273b073b953b853b253715361538492b0726052405186b0a6802160712031204210a3b7b375826550739563b06386537653b253425321536352605275325032 box30493_7_gram154_run0_eq (box30493_7_gram154_run32_eq)

def box30493_7_gram154 : Tree 12 := .close 64 0xb1a4a1b3b453b153438254313120421040b88265b1a48073215384924382b072873286b0b4802160312054104210a3b840b892b6a1768265a7b387b380b3b983b273b073b953b853b253715361538492b0726052405186b0a6802160712031204210a3b7b375826550739563b06386537653b253425321536352605275325032
private theorem box30493_7_gram154_checked : box30493_7_gram154.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram150_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram154_run (by decide +kernel)

def box30493_7_gram150 : Tree 12 := .split 11 0x403186b03120a073b072b2534051b375507370325032 3 5 (-36217506134546) box30493_7_gram151 box30493_7_gram154
private theorem box30493_7_gram150_checked : box30493_7_gram150.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram149_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram150_run box30493_7_gram150_left_eq box30493_7_gram150_right_eq box30493_7_gram151_checked box30493_7_gram154_checked

private def box30493_7_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram149_right.bind (run row30493Orientation.signs 10 0x4382421040313120507321539832763270322130))).map Grid.toRows)
private def box30493_7_gram155_run0 : Option (Grid 12) := box30493_7_gram155_run0Rows.map Grid.ofRows
private theorem box30493_7_gram155_run0_eq : (box30493_7_gram149_right.bind (run row30493Orientation.signs 10 0x4382421040313120507321539832763270322130)) = box30493_7_gram155_run0 := by decide +kernel

private theorem box30493_7_gram155_run : box30493_7_gram149_right.bind (run row30493Orientation.signs 10 0x4382421040313120507321539832763270322130) = box30493_7_gram155_run0 :=
  box30493_7_gram155_run0_eq

private def box30493_7_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram155_run0 0 0 3 5 (-36217506134546) false).map Grid.toRows)
private def box30493_7_gram155_left : Option (Grid 12) := box30493_7_gram155_leftRows.map Grid.ofRows
private theorem box30493_7_gram155_left_eq : splitChild? row30493Orientation.signs box30493_7_gram155_run0 0 0 3 5 (-36217506134546) false = box30493_7_gram155_left := by decide +kernel

private def box30493_7_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram155_run0 0 0 3 5 (-36217506134546) true).map Grid.toRows)
private def box30493_7_gram155_right : Option (Grid 12) := box30493_7_gram155_rightRows.map Grid.ofRows
private theorem box30493_7_gram155_right_eq : splitChild? row30493Orientation.signs box30493_7_gram155_run0 0 0 3 5 (-36217506134546) true = box30493_7_gram155_right := by decide +kernel

private def box30493_7_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram155_left.bind (run row30493Orientation.signs 32 0xb753756276b1b371b3617631b53171b5b375b1a4a1b3b563b45343827562a3b154314210a3b843b5b375b1a4a1848163b8537653b453b1537153615384924382756254314031712031204210b375826554938653765342532153635295327532))).map Grid.toRows)
private def box30493_7_gram156_run0 : Option (Grid 12) := box30493_7_gram156_run0Rows.map Grid.ofRows
private theorem box30493_7_gram156_run0_eq : (box30493_7_gram155_left.bind (run row30493Orientation.signs 32 0xb753756276b1b371b3617631b53171b5b375b1a4a1b3b563b45343827562a3b154314210a3b843b5b375b1a4a1848163b8537653b453b1537153615384924382756254314031712031204210b375826554938653765342532153635295327532)) = box30493_7_gram156_run0 := by decide +kernel

private def box30493_7_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram156_run0.bind (run row30493Orientation.signs 16 0xb753756276b1b371b3617631b53171b5b375b1a4a1b3b563b45343827562a3b1))).map Grid.toRows)
private def box30493_7_gram156_run32 : Option (Grid 12) := box30493_7_gram156_run32Rows.map Grid.ofRows
private theorem box30493_7_gram156_run32_eq : (box30493_7_gram156_run0.bind (run row30493Orientation.signs 16 0xb753756276b1b371b3617631b53171b5b375b1a4a1b3b563b45343827562a3b1)) = box30493_7_gram156_run32 := by decide +kernel

private theorem box30493_7_gram156_run : box30493_7_gram155_left.bind (run row30493Orientation.signs 48 0xb753756276b1b371b3617631b53171b5b375b1a4a1b3b563b45343827562a3b154314210a3b843b5b375b1a4a1848163b8537653b453b1537153615384924382756254314031712031204210b375826554938653765342532153635295327532) = box30493_7_gram156_run32 :=
  run_from_eq row30493Orientation.signs 32 16 0xb753756276b1b371b3617631b53171b5b375b1a4a1b3b563b45343827562a3b154314210a3b843b5b375b1a4a1848163b8537653b453b1537153615384924382756254314031712031204210b375826554938653765342532153635295327532 box30493_7_gram156_run0_eq (box30493_7_gram156_run32_eq)

def box30493_7_gram156 : Tree 12 := .close 48 0xb753756276b1b371b3617631b53171b5b375b1a4a1b3b563b45343827562a3b154314210a3b843b5b375b1a4a1848163b8537653b453b1537153615384924382756254314031712031204210b375826554938653765342532153635295327532
private theorem box30493_7_gram156_checked : box30493_7_gram156.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram155_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram156_run (by decide +kernel)

private def box30493_7_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram155_right.bind (run row30493Orientation.signs 18 0xb1a4a1b3a3b8b1a4a18481b3b853b453b15384924382543154104210b375215375325032))).map Grid.toRows)
private def box30493_7_gram157_run0 : Option (Grid 12) := box30493_7_gram157_run0Rows.map Grid.ofRows
private theorem box30493_7_gram157_run0_eq : (box30493_7_gram155_right.bind (run row30493Orientation.signs 18 0xb1a4a1b3a3b8b1a4a18481b3b853b453b15384924382543154104210b375215375325032)) = box30493_7_gram157_run0 := by decide +kernel

private theorem box30493_7_gram157_run : box30493_7_gram155_right.bind (run row30493Orientation.signs 18 0xb1a4a1b3a3b8b1a4a18481b3b853b453b15384924382543154104210b375215375325032) = box30493_7_gram157_run0 :=
  box30493_7_gram157_run0_eq

def box30493_7_gram157 : Tree 12 := .close 18 0xb1a4a1b3a3b8b1a4a18481b3b853b453b15384924382543154104210b375215375325032
private theorem box30493_7_gram157_checked : box30493_7_gram157.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram155_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram157_run (by decide +kernel)

def box30493_7_gram155 : Tree 12 := .split 10 0x4382421040313120507321539832763270322130 3 5 (-36217506134546) box30493_7_gram156 box30493_7_gram157
private theorem box30493_7_gram155_checked : box30493_7_gram155.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram149_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram155_run box30493_7_gram155_left_eq box30493_7_gram155_right_eq box30493_7_gram156_checked box30493_7_gram157_checked

def box30493_7_gram149 : Tree 12 := .split 1 0x5073 2 3 (129227262815585) box30493_7_gram150 box30493_7_gram155
private theorem box30493_7_gram149_checked : box30493_7_gram149.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram137_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram149_run box30493_7_gram149_left_eq box30493_7_gram149_right_eq box30493_7_gram150_checked box30493_7_gram155_checked

def box30493_7_gram137 : Tree 12 := .split 1 0x7032 3 5 (-51288410796312) box30493_7_gram138 box30493_7_gram149
private theorem box30493_7_gram137_checked : box30493_7_gram137.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram136_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram137_run box30493_7_gram137_left_eq box30493_7_gram137_right_eq box30493_7_gram138_checked box30493_7_gram149_checked

private def box30493_7_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram136_right.bind (run row30493Orientation.signs 2 0x90849832))).map Grid.toRows)
private def box30493_7_gram158_run0 : Option (Grid 12) := box30493_7_gram158_run0Rows.map Grid.ofRows
private theorem box30493_7_gram158_run0_eq : (box30493_7_gram136_right.bind (run row30493Orientation.signs 2 0x90849832)) = box30493_7_gram158_run0 := by decide +kernel

private theorem box30493_7_gram158_run : box30493_7_gram136_right.bind (run row30493Orientation.signs 2 0x90849832) = box30493_7_gram158_run0 :=
  box30493_7_gram158_run0_eq

def box30493_7_gram158 : Tree 12 := .close 2 0x90849832
private theorem box30493_7_gram158_checked : box30493_7_gram158.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram136_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram158_run (by decide +kernel)

def box30493_7_gram136 : Tree 12 := .split 0 0x0 2 3 (144509539697793) box30493_7_gram137 box30493_7_gram158
private theorem box30493_7_gram136_checked : box30493_7_gram136.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram134_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram136_run box30493_7_gram136_left_eq box30493_7_gram136_right_eq box30493_7_gram137_checked box30493_7_gram158_checked

def box30493_7_gram134 : Tree 12 := .split 5 0xb3613120215398322130 3 5 (-81430220119843) box30493_7_gram135 box30493_7_gram136
theorem box30493_7_gram134_checked : box30493_7_gram134.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram134_run box30493_7_gram134_left_eq box30493_7_gram134_right_eq box30493_7_gram135_checked box30493_7_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
