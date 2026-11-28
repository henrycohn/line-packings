module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram1394_run : box17503_11_gram1393_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1393_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1393_left

private def box17503_11_gram1394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1393_left 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1394_left : Option (Grid 11) := box17503_11_gram1394_leftRows.map Grid.ofRows
private theorem box17503_11_gram1394_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1393_left 0 0 8 10 (-87089276379344) false = box17503_11_gram1394_left := by decide +kernel

private def box17503_11_gram1394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1393_left 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1394_right : Option (Grid 11) := box17503_11_gram1394_rightRows.map Grid.ofRows
private theorem box17503_11_gram1394_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1393_left 0 0 8 10 (-87089276379344) true = box17503_11_gram1394_right := by decide +kernel

private def box17503_11_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1394_left.bind (run row17503Orientation.signs 6 0x95a895a1a251a941903191a8))).map Grid.toRows)
private def box17503_11_gram1395_run0 : Option (Grid 11) := box17503_11_gram1395_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1395_run0_eq : (box17503_11_gram1394_left.bind (run row17503Orientation.signs 6 0x95a895a1a251a941903191a8)) = box17503_11_gram1395_run0 := by decide +kernel

private theorem box17503_11_gram1395_run : box17503_11_gram1394_left.bind (run row17503Orientation.signs 6 0x95a895a1a251a941903191a8) = box17503_11_gram1395_run0 :=
  box17503_11_gram1395_run0_eq

private def box17503_11_gram1395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1395_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1395_left : Option (Grid 11) := box17503_11_gram1395_leftRows.map Grid.ofRows
private theorem box17503_11_gram1395_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1395_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1395_left := by decide +kernel

private def box17503_11_gram1395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1395_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1395_right : Option (Grid 11) := box17503_11_gram1395_rightRows.map Grid.ofRows
private theorem box17503_11_gram1395_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1395_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1395_right := by decide +kernel

private def box17503_11_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1395_left.bind (run row17503Orientation.signs 3 0x5198a0818031))).map Grid.toRows)
private def box17503_11_gram1396_run0 : Option (Grid 11) := box17503_11_gram1396_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1396_run0_eq : (box17503_11_gram1395_left.bind (run row17503Orientation.signs 3 0x5198a0818031)) = box17503_11_gram1396_run0 := by decide +kernel

private theorem box17503_11_gram1396_run : box17503_11_gram1395_left.bind (run row17503Orientation.signs 3 0x5198a0818031) = box17503_11_gram1396_run0 :=
  box17503_11_gram1396_run0_eq

private def box17503_11_gram1396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1396_run0 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram1396_left : Option (Grid 11) := box17503_11_gram1396_leftRows.map Grid.ofRows
private theorem box17503_11_gram1396_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1396_run0 0 0 1 10 (130756380179380) false = box17503_11_gram1396_left := by decide +kernel

private def box17503_11_gram1396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1396_run0 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram1396_right : Option (Grid 11) := box17503_11_gram1396_rightRows.map Grid.ofRows
private theorem box17503_11_gram1396_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1396_run0 0 0 1 10 (130756380179380) true = box17503_11_gram1396_right := by decide +kernel

private def box17503_11_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1396_left.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a251215050434031435154a164a995a853a851a840a1a381a941))).map Grid.toRows)
private def box17503_11_gram1397_run0 : Option (Grid 11) := box17503_11_gram1397_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1397_run0_eq : (box17503_11_gram1396_left.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a251215050434031435154a164a995a853a851a840a1a381a941)) = box17503_11_gram1397_run0 := by decide +kernel

private def box17503_11_gram1397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1397_run0.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a2512150504340314351))).map Grid.toRows)
private def box17503_11_gram1397_run8 : Option (Grid 11) := box17503_11_gram1397_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1397_run8_eq : (box17503_11_gram1397_run0.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a2512150504340314351)) = box17503_11_gram1397_run8 := by decide +kernel

private def box17503_11_gram1397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1397_run8.bind (run row17503Orientation.signs 2 0x829592a1))).map Grid.toRows)
private def box17503_11_gram1397_run16 : Option (Grid 11) := box17503_11_gram1397_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1397_run16_eq : (box17503_11_gram1397_run8.bind (run row17503Orientation.signs 2 0x829592a1)) = box17503_11_gram1397_run16 := by decide +kernel

private theorem box17503_11_gram1397_run : box17503_11_gram1396_left.bind (run row17503Orientation.signs 18 0x829592a1a285829592a1a251215050434031435154a164a995a853a851a840a1a381a941) = box17503_11_gram1397_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x829592a1a285829592a1a251215050434031435154a164a995a853a851a840a1a381a941 box17503_11_gram1397_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x829592a1a285829592a1a2512150504340314351 box17503_11_gram1397_run8_eq (box17503_11_gram1397_run16_eq))

private def box17503_11_gram1397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1397_run16 0 0 8 10 (-93327434065064) false).map Grid.toRows)
private def box17503_11_gram1397_left : Option (Grid 11) := box17503_11_gram1397_leftRows.map Grid.ofRows
private theorem box17503_11_gram1397_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1397_run16 0 0 8 10 (-93327434065064) false = box17503_11_gram1397_left := by decide +kernel

private def box17503_11_gram1397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1397_run16 0 0 8 10 (-93327434065064) true).map Grid.toRows)
private def box17503_11_gram1397_right : Option (Grid 11) := box17503_11_gram1397_rightRows.map Grid.ofRows
private theorem box17503_11_gram1397_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1397_run16 0 0 8 10 (-93327434065064) true = box17503_11_gram1397_right := by decide +kernel

private def box17503_11_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1397_left.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a582956194605275a192a16571a251213064a995a851983295619475a192a19381a251a941215095a853a891a861a851a8718387a1a381))).map Grid.toRows)
private def box17503_11_gram1398_run0 : Option (Grid 11) := box17503_11_gram1398_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1398_run0_eq : (box17503_11_gram1397_left.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a582956194605275a192a16571a251213064a995a851983295619475a192a19381a251a941215095a853a891a861a851a8718387a1a381)) = box17503_11_gram1398_run0 := by decide +kernel

private def box17503_11_gram1398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1398_run0.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a582956194605275a192a16571a251213064a995a851983295619475a192a19381a251a9412150))).map Grid.toRows)
private def box17503_11_gram1398_run8 : Option (Grid 11) := box17503_11_gram1398_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1398_run8_eq : (box17503_11_gram1398_run0.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a582956194605275a192a16571a251213064a995a851983295619475a192a19381a251a9412150)) = box17503_11_gram1398_run8 := by decide +kernel

private def box17503_11_gram1398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1398_run8.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a582956194605275a192a16571a251213064a995a85198))).map Grid.toRows)
private def box17503_11_gram1398_run16 : Option (Grid 11) := box17503_11_gram1398_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1398_run16_eq : (box17503_11_gram1398_run8.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a582956194605275a192a16571a251213064a995a85198)) = box17503_11_gram1398_run16 := by decide +kernel

private def box17503_11_gram1398_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1398_run16.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a5829561946052))).map Grid.toRows)
private def box17503_11_gram1398_run24 : Option (Grid 11) := box17503_11_gram1398_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1398_run24_eq : (box17503_11_gram1398_run16.bind (run row17503Orientation.signs 8 0x7152726121306120321032a882a5829561946052)) = box17503_11_gram1398_run24 := by decide +kernel

private def box17503_11_gram1398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1398_run24.bind (run row17503Orientation.signs 2 0x71527261))).map Grid.toRows)
private def box17503_11_gram1398_run32 : Option (Grid 11) := box17503_11_gram1398_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1398_run32_eq : (box17503_11_gram1398_run24.bind (run row17503Orientation.signs 2 0x71527261)) = box17503_11_gram1398_run32 := by decide +kernel

private theorem box17503_11_gram1398_run : box17503_11_gram1397_left.bind (run row17503Orientation.signs 34 0x7152726121306120321032a882a582956194605275a192a16571a251213064a995a851983295619475a192a19381a251a941215095a853a891a861a851a8718387a1a381) = box17503_11_gram1398_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x7152726121306120321032a882a582956194605275a192a16571a251213064a995a851983295619475a192a19381a251a941215095a853a891a861a851a8718387a1a381 box17503_11_gram1398_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x7152726121306120321032a882a582956194605275a192a16571a251213064a995a851983295619475a192a19381a251a9412150 box17503_11_gram1398_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x7152726121306120321032a882a582956194605275a192a16571a251213064a995a85198 box17503_11_gram1398_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x7152726121306120321032a882a5829561946052 box17503_11_gram1398_run24_eq (box17503_11_gram1398_run32_eq))))

def box17503_11_gram1398 : Tree 11 := .close 34 0x7152726121306120321032a882a582956194605275a192a16571a251213064a995a851983295619475a192a19381a251a941215095a853a891a861a851a8718387a1a381
private theorem box17503_11_gram1398_checked : box17503_11_gram1398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1397_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1398_run (by decide +kernel)

private def box17503_11_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1397_right.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a882a58295a2856194504392a14351a2512130321095a832a882a5829592a19081a251a941215095a853a891a851a8a285a381))).map Grid.toRows)
private def box17503_11_gram1399_run0 : Option (Grid 11) := box17503_11_gram1399_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1399_run0_eq : (box17503_11_gram1397_right.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a882a58295a2856194504392a14351a2512130321095a832a882a5829592a19081a251a941215095a853a891a851a8a285a381)) = box17503_11_gram1399_run0 := by decide +kernel

private def box17503_11_gram1399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1399_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a882a58295a2856194504392a14351a2512130321095a832a882a5829592a19081a251))).map Grid.toRows)
private def box17503_11_gram1399_run8 : Option (Grid 11) := box17503_11_gram1399_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1399_run8_eq : (box17503_11_gram1399_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a882a58295a2856194504392a14351a2512130321095a832a882a5829592a19081a251)) = box17503_11_gram1399_run8 := by decide +kernel

private def box17503_11_gram1399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1399_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a882a58295a2856194504392a14351a2512130))).map Grid.toRows)
private def box17503_11_gram1399_run16 : Option (Grid 11) := box17503_11_gram1399_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1399_run16_eq : (box17503_11_gram1399_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a882a58295a2856194504392a14351a2512130)) = box17503_11_gram1399_run16 := by decide +kernel

private def box17503_11_gram1399_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1399_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a882a5))).map Grid.toRows)
private def box17503_11_gram1399_run24 : Option (Grid 11) := box17503_11_gram1399_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1399_run24_eq : (box17503_11_gram1399_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a882a5)) = box17503_11_gram1399_run24 := by decide +kernel

private def box17503_11_gram1399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1399_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052))).map Grid.toRows)
private def box17503_11_gram1399_run32 : Option (Grid 11) := box17503_11_gram1399_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1399_run32_eq : (box17503_11_gram1399_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a59052)) = box17503_11_gram1399_run32 := by decide +kernel

private def box17503_11_gram1399_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1399_run32.bind (run row17503Orientation.signs 4 0xa291a2717261a251))).map Grid.toRows)
private def box17503_11_gram1399_run40 : Option (Grid 11) := box17503_11_gram1399_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1399_run40_eq : (box17503_11_gram1399_run32.bind (run row17503Orientation.signs 4 0xa291a2717261a251)) = box17503_11_gram1399_run40 := by decide +kernel

private theorem box17503_11_gram1399_run : box17503_11_gram1397_right.bind (run row17503Orientation.signs 44 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a882a58295a2856194504392a14351a2512130321095a832a882a5829592a19081a251a941215095a853a891a851a8a285a381) = box17503_11_gram1399_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a882a58295a2856194504392a14351a2512130321095a832a882a5829592a19081a251a941215095a853a891a851a8a285a381 box17503_11_gram1399_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a882a58295a2856194504392a14351a2512130321095a832a882a5829592a19081a251 box17503_11_gram1399_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a882a58295a2856194504392a14351a2512130 box17503_11_gram1399_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a882a5 box17503_11_gram1399_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa291a2717261a251a941918021306120321032a882a59052 box17503_11_gram1399_run32_eq (box17503_11_gram1399_run40_eq)))))

def box17503_11_gram1399 : Tree 11 := .close 44 0xa291a2717261a251a941918021306120321032a882a59052605292a1a25150212130321032a882a58295a2856194504392a14351a2512130321095a832a882a5829592a19081a251a941215095a853a891a851a8a285a381
private theorem box17503_11_gram1399_checked : box17503_11_gram1399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1397_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1399_run (by decide +kernel)

def box17503_11_gram1397 : Tree 11 := .split 18 0x829592a1a285829592a1a251215050434031435154a164a995a853a851a840a1a381a941 8 10 (-93327434065064) box17503_11_gram1398 box17503_11_gram1399
private theorem box17503_11_gram1397_checked : box17503_11_gram1397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1396_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1397_run box17503_11_gram1397_left_eq box17503_11_gram1397_right_eq box17503_11_gram1398_checked box17503_11_gram1399_checked

private def box17503_11_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1396_right.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571a251648021306120321032956194605292a186716571a2514031215064a995a86194504375a154a1938190814351a94164a953a891a861a851a891a451a4718387a184a154a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_11_gram1400_run0 : Option (Grid 11) := box17503_11_gram1400_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1400_run0_eq : (box17503_11_gram1396_right.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571a251648021306120321032956194605292a186716571a2514031215064a995a86194504375a154a1938190814351a94164a953a891a861a851a891a451a4718387a184a154a140a1a381a081a941a031)) = box17503_11_gram1400_run0 := by decide +kernel

private def box17503_11_gram1400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1400_run0.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571a251648021306120321032956194605292a186716571a2514031215064a995a86194504375a154a1938190814351a94164a953a891a861a851a891a451a47183))).map Grid.toRows)
private def box17503_11_gram1400_run8 : Option (Grid 11) := box17503_11_gram1400_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1400_run8_eq : (box17503_11_gram1400_run0.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571a251648021306120321032956194605292a186716571a2514031215064a995a86194504375a154a1938190814351a94164a953a891a861a851a891a451a47183)) = box17503_11_gram1400_run8 := by decide +kernel

private def box17503_11_gram1400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1400_run8.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571a251648021306120321032956194605292a186716571a2514031215064a995a86194504375a154a1938190814351a941))).map Grid.toRows)
private def box17503_11_gram1400_run16 : Option (Grid 11) := box17503_11_gram1400_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1400_run16_eq : (box17503_11_gram1400_run8.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571a251648021306120321032956194605292a186716571a2514031215064a995a86194504375a154a1938190814351a941)) = box17503_11_gram1400_run16 := by decide +kernel

private def box17503_11_gram1400_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1400_run16.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571a251648021306120321032956194605292a186716571a2514031215064a995a8))).map Grid.toRows)
private def box17503_11_gram1400_run24 : Option (Grid 11) := box17503_11_gram1400_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1400_run24_eq : (box17503_11_gram1400_run16.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571a251648021306120321032956194605292a186716571a2514031215064a995a8)) = box17503_11_gram1400_run24 := by decide +kernel

private def box17503_11_gram1400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1400_run24.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571a2516480213061203210329561946052))).map Grid.toRows)
private def box17503_11_gram1400_run32 : Option (Grid 11) := box17503_11_gram1400_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1400_run32_eq : (box17503_11_gram1400_run24.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571a2516480213061203210329561946052)) = box17503_11_gram1400_run32 := by decide +kernel

private def box17503_11_gram1400_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1400_run32.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571))).map Grid.toRows)
private def box17503_11_gram1400_run40 : Option (Grid 11) := box17503_11_gram1400_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1400_run40_eq : (box17503_11_gram1400_run32.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571)) = box17503_11_gram1400_run40 := by decide +kernel

private def box17503_11_gram1400_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1400_run40.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a2717261a2517251502121306120321032a8))).map Grid.toRows)
private def box17503_11_gram1400_run48 : Option (Grid 11) := box17503_11_gram1400_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1400_run48_eq : (box17503_11_gram1400_run40.bind (run row17503Orientation.signs 8 0x907297627062605292a16571a2717261a2517251502121306120321032a8)) = box17503_11_gram1400_run48 := by decide +kernel

private def box17503_11_gram1400_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1400_run48.bind (run row17503Orientation.signs 7 0x907297627062605292a16571a271))).map Grid.toRows)
private def box17503_11_gram1400_run56 : Option (Grid 11) := box17503_11_gram1400_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1400_run56_eq : (box17503_11_gram1400_run48.bind (run row17503Orientation.signs 7 0x907297627062605292a16571a271)) = box17503_11_gram1400_run56 := by decide +kernel

private theorem box17503_11_gram1400_run : box17503_11_gram1396_right.bind (run row17503Orientation.signs 63 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571a251648021306120321032956194605292a186716571a2514031215064a995a86194504375a154a1938190814351a94164a953a891a861a851a891a451a4718387a184a154a140a1a381a081a941a031) = box17503_11_gram1400_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571a251648021306120321032956194605292a186716571a2514031215064a995a86194504375a154a1938190814351a94164a953a891a861a851a891a451a4718387a184a154a140a1a381a081a941a031 box17503_11_gram1400_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571a251648021306120321032956194605292a186716571a2514031215064a995a86194504375a154a1938190814351a94164a953a891a861a851a891a451a47183 box17503_11_gram1400_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571a251648021306120321032956194605292a186716571a2514031215064a995a86194504375a154a1938190814351a941 box17503_11_gram1400_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571a251648021306120321032956194605292a186716571a2514031215064a995a8 box17503_11_gram1400_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571a2516480213061203210329561946052 box17503_11_gram1400_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571 box17503_11_gram1400_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x907297627062605292a16571a2717261a2517251502121306120321032a8 box17503_11_gram1400_run48_eq (box17503_11_gram1400_run56_eq)))))))

def box17503_11_gram1400 : Tree 11 := .close 63 0x907297627062605292a16571a2717261a2517251502121306120321032a8509882a5829561949052605292a16571a251648021306120321032956194605292a186716571a2514031215064a995a86194504375a154a1938190814351a94164a953a891a861a851a891a451a4718387a184a154a140a1a381a081a941a031
private theorem box17503_11_gram1400_checked : box17503_11_gram1400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1396_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1400_run (by decide +kernel)

def box17503_11_gram1396 : Tree 11 := .split 3 0x5198a0818031 1 10 (130756380179380) box17503_11_gram1397 box17503_11_gram1400
private theorem box17503_11_gram1396_checked : box17503_11_gram1396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1395_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1396_run box17503_11_gram1396_left_eq box17503_11_gram1396_right_eq box17503_11_gram1397_checked box17503_11_gram1400_checked

private def box17503_11_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1395_right.bind (run row17503Orientation.signs 8 0xa9219280923082302130321082a932a882959052a2519231823150212130321095a832a8519882a59081a251a941503121a0a21053a891a851a8a381a0818031))).map Grid.toRows)
private def box17503_11_gram1401_run0 : Option (Grid 11) := box17503_11_gram1401_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1401_run0_eq : (box17503_11_gram1395_right.bind (run row17503Orientation.signs 8 0xa9219280923082302130321082a932a882959052a2519231823150212130321095a832a8519882a59081a251a941503121a0a21053a891a851a8a381a0818031)) = box17503_11_gram1401_run0 := by decide +kernel

private def box17503_11_gram1401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1401_run0.bind (run row17503Orientation.signs 8 0xa9219280923082302130321082a932a882959052a2519231823150212130321095a832a8519882a59081a251a9415031))).map Grid.toRows)
private def box17503_11_gram1401_run8 : Option (Grid 11) := box17503_11_gram1401_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1401_run8_eq : (box17503_11_gram1401_run0.bind (run row17503Orientation.signs 8 0xa9219280923082302130321082a932a882959052a2519231823150212130321095a832a8519882a59081a251a9415031)) = box17503_11_gram1401_run8 := by decide +kernel

private def box17503_11_gram1401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1401_run8.bind (run row17503Orientation.signs 8 0xa9219280923082302130321082a932a882959052a25192318231502121303210))).map Grid.toRows)
private def box17503_11_gram1401_run16 : Option (Grid 11) := box17503_11_gram1401_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1401_run16_eq : (box17503_11_gram1401_run8.bind (run row17503Orientation.signs 8 0xa9219280923082302130321082a932a882959052a25192318231502121303210)) = box17503_11_gram1401_run16 := by decide +kernel

private def box17503_11_gram1401_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1401_run16.bind (run row17503Orientation.signs 8 0xa9219280923082302130321082a932a8))).map Grid.toRows)
private def box17503_11_gram1401_run24 : Option (Grid 11) := box17503_11_gram1401_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1401_run24_eq : (box17503_11_gram1401_run16.bind (run row17503Orientation.signs 8 0xa9219280923082302130321082a932a8)) = box17503_11_gram1401_run24 := by decide +kernel

private theorem box17503_11_gram1401_run : box17503_11_gram1395_right.bind (run row17503Orientation.signs 32 0xa9219280923082302130321082a932a882959052a2519231823150212130321095a832a8519882a59081a251a941503121a0a21053a891a851a8a381a0818031) = box17503_11_gram1401_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa9219280923082302130321082a932a882959052a2519231823150212130321095a832a8519882a59081a251a941503121a0a21053a891a851a8a381a0818031 box17503_11_gram1401_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa9219280923082302130321082a932a882959052a2519231823150212130321095a832a8519882a59081a251a9415031 box17503_11_gram1401_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa9219280923082302130321082a932a882959052a25192318231502121303210 box17503_11_gram1401_run16_eq (box17503_11_gram1401_run24_eq)))

def box17503_11_gram1401 : Tree 11 := .close 32 0xa9219280923082302130321082a932a882959052a2519231823150212130321095a832a8519882a59081a251a941503121a0a21053a891a851a8a381a0818031
private theorem box17503_11_gram1401_checked : box17503_11_gram1401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1395_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1401_run (by decide +kernel)

def box17503_11_gram1395 : Tree 11 := .split 6 0x95a895a1a251a941903191a8 1 8 (187267179800668) box17503_11_gram1396 box17503_11_gram1401
private theorem box17503_11_gram1395_checked : box17503_11_gram1395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1394_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1395_run box17503_11_gram1395_left_eq box17503_11_gram1395_right_eq box17503_11_gram1396_checked box17503_11_gram1401_checked

private def box17503_11_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1394_right.bind (run row17503Orientation.signs 3 0x903154a153a8))).map Grid.toRows)
private def box17503_11_gram1402_run0 : Option (Grid 11) := box17503_11_gram1402_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1402_run0_eq : (box17503_11_gram1394_right.bind (run row17503Orientation.signs 3 0x903154a153a8)) = box17503_11_gram1402_run0 := by decide +kernel

private theorem box17503_11_gram1402_run : box17503_11_gram1394_right.bind (run row17503Orientation.signs 3 0x903154a153a8) = box17503_11_gram1402_run0 :=
  box17503_11_gram1402_run0_eq

private def box17503_11_gram1402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1402_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1402_left : Option (Grid 11) := box17503_11_gram1402_leftRows.map Grid.ofRows
private theorem box17503_11_gram1402_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1402_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1402_left := by decide +kernel

private def box17503_11_gram1402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1402_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1402_right : Option (Grid 11) := box17503_11_gram1402_rightRows.map Grid.ofRows
private theorem box17503_11_gram1402_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1402_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1402_right := by decide +kernel

private def box17503_11_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1402_left.bind (run row17503Orientation.signs 4 0x9543938143818031))).map Grid.toRows)
private def box17503_11_gram1403_run0 : Option (Grid 11) := box17503_11_gram1403_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1403_run0_eq : (box17503_11_gram1402_left.bind (run row17503Orientation.signs 4 0x9543938143818031)) = box17503_11_gram1403_run0 := by decide +kernel

private theorem box17503_11_gram1403_run : box17503_11_gram1402_left.bind (run row17503Orientation.signs 4 0x9543938143818031) = box17503_11_gram1403_run0 :=
  box17503_11_gram1403_run0_eq

private def box17503_11_gram1403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1403_run0 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram1403_left : Option (Grid 11) := box17503_11_gram1403_leftRows.map Grid.ofRows
private theorem box17503_11_gram1403_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1403_run0 0 0 1 10 (130756380179380) false = box17503_11_gram1403_left := by decide +kernel

private def box17503_11_gram1403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1403_run0 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram1403_right : Option (Grid 11) := box17503_11_gram1403_rightRows.map Grid.ofRows
private theorem box17503_11_gram1403_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1403_run0 0 0 1 10 (130756380179380) true = box17503_11_gram1403_right := by decide +kernel

private def box17503_11_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1403_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a9434381a081a25151a8a08384a1a381a941))).map Grid.toRows)
private def box17503_11_gram1404_run0 : Option (Grid 11) := box17503_11_gram1404_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1404_run0_eq : (box17503_11_gram1403_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a9434381a081a25151a8a08384a1a381a941)) = box17503_11_gram1404_run0 := by decide +kernel

private def box17503_11_gram1404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1404_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943))).map Grid.toRows)
private def box17503_11_gram1404_run8 : Option (Grid 11) := box17503_11_gram1404_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1404_run8_eq : (box17503_11_gram1404_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943)) = box17503_11_gram1404_run8 := by decide +kernel

private theorem box17503_11_gram1404_run : box17503_11_gram1403_left.bind (run row17503Orientation.signs 16 0xa25121a093a8a943a25121a093a8a9434381a081a25151a8a08384a1a381a941) = box17503_11_gram1404_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa25121a093a8a943a25121a093a8a9434381a081a25151a8a08384a1a381a941 box17503_11_gram1404_run0_eq (box17503_11_gram1404_run8_eq)

private def box17503_11_gram1404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1404_run8 0 0 8 10 (-80851118693625) false).map Grid.toRows)
private def box17503_11_gram1404_left : Option (Grid 11) := box17503_11_gram1404_leftRows.map Grid.ofRows
private theorem box17503_11_gram1404_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1404_run8 0 0 8 10 (-80851118693625) false = box17503_11_gram1404_left := by decide +kernel

private def box17503_11_gram1404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1404_run8 0 0 8 10 (-80851118693625) true).map Grid.toRows)
private def box17503_11_gram1404_right : Option (Grid 11) := box17503_11_gram1404_rightRows.map Grid.ofRows
private theorem box17503_11_gram1404_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1404_run8 0 0 8 10 (-80851118693625) true = box17503_11_gram1404_right := by decide +kernel

private def box17503_11_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1404_left.bind (run row17503Orientation.signs 8 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a86598429682a58295a2856194a94390439052605292a14351a25150212130321064a995a832a882a58295a943504354a192a14381a25121a095a893a853a891a851a8a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1405_run0 : Option (Grid 11) := box17503_11_gram1405_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1405_run0_eq : (box17503_11_gram1404_left.bind (run row17503Orientation.signs 8 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a86598429682a58295a2856194a94390439052605292a14351a25150212130321064a995a832a882a58295a943504354a192a14381a25121a095a893a853a891a851a8a94384a140a1a381a081a25121a0)) = box17503_11_gram1405_run0 := by decide +kernel

private def box17503_11_gram1405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1405_run0.bind (run row17503Orientation.signs 8 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a86598429682a58295a2856194a94390439052605292a14351a25150212130321064a995a832a882a58295a943504354a192a14381a25121a095a893a853a891a8))).map Grid.toRows)
private def box17503_11_gram1405_run8 : Option (Grid 11) := box17503_11_gram1405_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1405_run8_eq : (box17503_11_gram1405_run0.bind (run row17503Orientation.signs 8 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a86598429682a58295a2856194a94390439052605292a14351a25150212130321064a995a832a882a58295a943504354a192a14381a25121a095a893a853a891a8)) = box17503_11_gram1405_run8 := by decide +kernel

private def box17503_11_gram1405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1405_run8.bind (run row17503Orientation.signs 8 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a86598429682a58295a2856194a94390439052605292a14351a25150212130321064a995a832a882a58295a943504354a1))).map Grid.toRows)
private def box17503_11_gram1405_run16 : Option (Grid 11) := box17503_11_gram1405_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1405_run16_eq : (box17503_11_gram1405_run8.bind (run row17503Orientation.signs 8 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a86598429682a58295a2856194a94390439052605292a14351a25150212130321064a995a832a882a58295a943504354a1)) = box17503_11_gram1405_run16 := by decide +kernel

private def box17503_11_gram1405_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1405_run16.bind (run row17503Orientation.signs 8 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a86598429682a58295a2856194a94390439052605292a14351a251502121303210))).map Grid.toRows)
private def box17503_11_gram1405_run24 : Option (Grid 11) := box17503_11_gram1405_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1405_run24_eq : (box17503_11_gram1405_run16.bind (run row17503Orientation.signs 8 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a86598429682a58295a2856194a94390439052605292a14351a251502121303210)) = box17503_11_gram1405_run24 := by decide +kernel

private def box17503_11_gram1405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1405_run24.bind (run row17503Orientation.signs 8 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a86598429682a58295a2856194a9439043))).map Grid.toRows)
private def box17503_11_gram1405_run32 : Option (Grid 11) := box17503_11_gram1405_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1405_run32_eq : (box17503_11_gram1405_run24.bind (run row17503Orientation.signs 8 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a86598429682a58295a2856194a9439043)) = box17503_11_gram1405_run32 := by decide +kernel

private def box17503_11_gram1405_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1405_run32.bind (run row17503Orientation.signs 8 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a8))).map Grid.toRows)
private def box17503_11_gram1405_run40 : Option (Grid 11) := box17503_11_gram1405_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1405_run40_eq : (box17503_11_gram1405_run32.bind (run row17503Orientation.signs 8 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a8)) = box17503_11_gram1405_run40 := by decide +kernel

private def box17503_11_gram1405_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1405_run40.bind (run row17503Orientation.signs 8 0x62944293649264828652645292a142a1a25142518231))).map Grid.toRows)
private def box17503_11_gram1405_run48 : Option (Grid 11) := box17503_11_gram1405_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1405_run48_eq : (box17503_11_gram1405_run40.bind (run row17503Orientation.signs 8 0x62944293649264828652645292a142a1a25142518231)) = box17503_11_gram1405_run48 := by decide +kernel

private def box17503_11_gram1405_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1405_run48.bind (run row17503Orientation.signs 3 0x629442936492))).map Grid.toRows)
private def box17503_11_gram1405_run56 : Option (Grid 11) := box17503_11_gram1405_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1405_run56_eq : (box17503_11_gram1405_run48.bind (run row17503Orientation.signs 3 0x629442936492)) = box17503_11_gram1405_run56 := by decide +kernel

private theorem box17503_11_gram1405_run : box17503_11_gram1404_left.bind (run row17503Orientation.signs 59 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a86598429682a58295a2856194a94390439052605292a14351a25150212130321064a995a832a882a58295a943504354a192a14381a25121a095a893a853a891a851a8a94384a140a1a381a081a25121a0) = box17503_11_gram1405_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a86598429682a58295a2856194a94390439052605292a14351a25150212130321064a995a832a882a58295a943504354a192a14381a25121a095a893a853a891a851a8a94384a140a1a381a081a25121a0 box17503_11_gram1405_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a86598429682a58295a2856194a94390439052605292a14351a25150212130321064a995a832a882a58295a943504354a192a14381a25121a095a893a853a891a8 box17503_11_gram1405_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a86598429682a58295a2856194a94390439052605292a14351a25150212130321064a995a832a882a58295a943504354a1 box17503_11_gram1405_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a86598429682a58295a2856194a94390439052605292a14351a251502121303210 box17503_11_gram1405_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a86598429682a58295a2856194a9439043 box17503_11_gram1405_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a8 box17503_11_gram1405_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x62944293649264828652645292a142a1a25142518231 box17503_11_gram1405_run48_eq (box17503_11_gram1405_run56_eq)))))))

def box17503_11_gram1405 : Tree 11 := .close 59 0x62944293649264828652645292a142a1a2514251823165218490918021306120321082a932a86598429682a58295a2856194a94390439052605292a14351a25150212130321064a995a832a882a58295a943504354a192a14381a25121a095a893a853a891a851a8a94384a140a1a381a081a25121a0
private theorem box17503_11_gram1405_checked : box17503_11_gram1405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1404_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1405_run (by decide +kernel)

private def box17503_11_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1404_right.bind (run row17503Orientation.signs 8 0x429342a1a251213043104210321093a832a8409882a58295a285a943905292a1a25150212130321095a893a832a882a58295a943504392a14381a25121a095a893a853a851a8a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1406_run0 : Option (Grid 11) := box17503_11_gram1406_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1406_run0_eq : (box17503_11_gram1404_right.bind (run row17503Orientation.signs 8 0x429342a1a251213043104210321093a832a8409882a58295a285a943905292a1a25150212130321095a893a832a882a58295a943504392a14381a25121a095a893a853a851a8a94384a140a1a381a081a25121a0)) = box17503_11_gram1406_run0 := by decide +kernel

private def box17503_11_gram1406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1406_run0.bind (run row17503Orientation.signs 8 0x429342a1a251213043104210321093a832a8409882a58295a285a943905292a1a25150212130321095a893a832a882a58295a943504392a14381a25121a095a893a853a8))).map Grid.toRows)
private def box17503_11_gram1406_run8 : Option (Grid 11) := box17503_11_gram1406_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1406_run8_eq : (box17503_11_gram1406_run0.bind (run row17503Orientation.signs 8 0x429342a1a251213043104210321093a832a8409882a58295a285a943905292a1a25150212130321095a893a832a882a58295a943504392a14381a25121a095a893a853a8)) = box17503_11_gram1406_run8 := by decide +kernel

private def box17503_11_gram1406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1406_run8.bind (run row17503Orientation.signs 8 0x429342a1a251213043104210321093a832a8409882a58295a285a943905292a1a25150212130321095a893a832a882a58295a943))).map Grid.toRows)
private def box17503_11_gram1406_run16 : Option (Grid 11) := box17503_11_gram1406_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1406_run16_eq : (box17503_11_gram1406_run8.bind (run row17503Orientation.signs 8 0x429342a1a251213043104210321093a832a8409882a58295a285a943905292a1a25150212130321095a893a832a882a58295a943)) = box17503_11_gram1406_run16 := by decide +kernel

private def box17503_11_gram1406_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1406_run16.bind (run row17503Orientation.signs 8 0x429342a1a251213043104210321093a832a8409882a58295a285a943905292a1a2515021))).map Grid.toRows)
private def box17503_11_gram1406_run24 : Option (Grid 11) := box17503_11_gram1406_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1406_run24_eq : (box17503_11_gram1406_run16.bind (run row17503Orientation.signs 8 0x429342a1a251213043104210321093a832a8409882a58295a285a943905292a1a2515021)) = box17503_11_gram1406_run24 := by decide +kernel

private def box17503_11_gram1406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1406_run24.bind (run row17503Orientation.signs 8 0x429342a1a251213043104210321093a832a84098))).map Grid.toRows)
private def box17503_11_gram1406_run32 : Option (Grid 11) := box17503_11_gram1406_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1406_run32_eq : (box17503_11_gram1406_run24.bind (run row17503Orientation.signs 8 0x429342a1a251213043104210321093a832a84098)) = box17503_11_gram1406_run32 := by decide +kernel

private def box17503_11_gram1406_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1406_run32.bind (run row17503Orientation.signs 2 0x429342a1))).map Grid.toRows)
private def box17503_11_gram1406_run40 : Option (Grid 11) := box17503_11_gram1406_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1406_run40_eq : (box17503_11_gram1406_run32.bind (run row17503Orientation.signs 2 0x429342a1)) = box17503_11_gram1406_run40 := by decide +kernel

private theorem box17503_11_gram1406_run : box17503_11_gram1404_right.bind (run row17503Orientation.signs 42 0x429342a1a251213043104210321093a832a8409882a58295a285a943905292a1a25150212130321095a893a832a882a58295a943504392a14381a25121a095a893a853a851a8a94384a140a1a381a081a25121a0) = box17503_11_gram1406_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x429342a1a251213043104210321093a832a8409882a58295a285a943905292a1a25150212130321095a893a832a882a58295a943504392a14381a25121a095a893a853a851a8a94384a140a1a381a081a25121a0 box17503_11_gram1406_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x429342a1a251213043104210321093a832a8409882a58295a285a943905292a1a25150212130321095a893a832a882a58295a943504392a14381a25121a095a893a853a8 box17503_11_gram1406_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x429342a1a251213043104210321093a832a8409882a58295a285a943905292a1a25150212130321095a893a832a882a58295a943 box17503_11_gram1406_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x429342a1a251213043104210321093a832a8409882a58295a285a943905292a1a2515021 box17503_11_gram1406_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x429342a1a251213043104210321093a832a84098 box17503_11_gram1406_run32_eq (box17503_11_gram1406_run40_eq)))))

def box17503_11_gram1406 : Tree 11 := .close 42 0x429342a1a251213043104210321093a832a8409882a58295a285a943905292a1a25150212130321095a893a832a882a58295a943504392a14381a25121a095a893a853a851a8a94384a140a1a381a081a25121a0
private theorem box17503_11_gram1406_checked : box17503_11_gram1406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1404_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1406_run (by decide +kernel)

def box17503_11_gram1404 : Tree 11 := .split 16 0xa25121a093a8a943a25121a093a8a9434381a081a25151a8a08384a1a381a941 8 10 (-80851118693625) box17503_11_gram1405 box17503_11_gram1406
private theorem box17503_11_gram1404_checked : box17503_11_gram1404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1403_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1404_run box17503_11_gram1404_left_eq box17503_11_gram1404_right_eq box17503_11_gram1405_checked box17503_11_gram1406_checked

private def box17503_11_gram1407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1403_right.bind (run row17503Orientation.signs 8 0x829592a1a25121505043403195a854a193814381a94153a891a851a891a451a484a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1407_run0 : Option (Grid 11) := box17503_11_gram1407_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1407_run0_eq : (box17503_11_gram1403_right.bind (run row17503Orientation.signs 8 0x829592a1a25121505043403195a854a193814381a94153a891a851a891a451a484a140a1a381a081)) = box17503_11_gram1407_run0 := by decide +kernel

private def box17503_11_gram1407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1407_run0.bind (run row17503Orientation.signs 8 0x829592a1a25121505043403195a854a193814381a94153a8))).map Grid.toRows)
private def box17503_11_gram1407_run8 : Option (Grid 11) := box17503_11_gram1407_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1407_run8_eq : (box17503_11_gram1407_run0.bind (run row17503Orientation.signs 8 0x829592a1a25121505043403195a854a193814381a94153a8)) = box17503_11_gram1407_run8 := by decide +kernel

private def box17503_11_gram1407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1407_run8.bind (run row17503Orientation.signs 4 0x829592a1a2512150))).map Grid.toRows)
private def box17503_11_gram1407_run16 : Option (Grid 11) := box17503_11_gram1407_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1407_run16_eq : (box17503_11_gram1407_run8.bind (run row17503Orientation.signs 4 0x829592a1a2512150)) = box17503_11_gram1407_run16 := by decide +kernel

private theorem box17503_11_gram1407_run : box17503_11_gram1403_right.bind (run row17503Orientation.signs 20 0x829592a1a25121505043403195a854a193814381a94153a891a851a891a451a484a140a1a381a081) = box17503_11_gram1407_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x829592a1a25121505043403195a854a193814381a94153a891a851a891a451a484a140a1a381a081 box17503_11_gram1407_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x829592a1a25121505043403195a854a193814381a94153a8 box17503_11_gram1407_run8_eq (box17503_11_gram1407_run16_eq))

private def box17503_11_gram1407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1407_run16 0 0 8 10 (-80851118693625) false).map Grid.toRows)
private def box17503_11_gram1407_left : Option (Grid 11) := box17503_11_gram1407_leftRows.map Grid.ofRows
private theorem box17503_11_gram1407_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1407_run16 0 0 8 10 (-80851118693625) false = box17503_11_gram1407_left := by decide +kernel

private def box17503_11_gram1407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1407_run16 0 0 8 10 (-80851118693625) true).map Grid.toRows)
private def box17503_11_gram1407_right : Option (Grid 11) := box17503_11_gram1407_rightRows.map Grid.ofRows
private theorem box17503_11_gram1407_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1407_run16 0 0 8 10 (-80851118693625) true = box17503_11_gram1407_right := by decide +kernel

private def box17503_11_gram1408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1407_left.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a25150212130321064a995a832a8659882a58295a285a943504392a14351a2514031215095a893a88295a943504375a154a192a1938190814351a251215095a853a891a851a850a886a7a2857183a94387a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1408_run0 : Option (Grid 11) := box17503_11_gram1408_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1408_run0_eq : (box17503_11_gram1407_left.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a25150212130321064a995a832a8659882a58295a285a943504392a14351a2514031215095a893a88295a943504375a154a192a1938190814351a251215095a853a891a851a850a886a7a2857183a94387a140a1a381a081)) = box17503_11_gram1408_run0 := by decide +kernel

private def box17503_11_gram1408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1408_run0.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a25150212130321064a995a832a8659882a58295a285a943504392a14351a2514031215095a893a88295a943504375a154a192a1938190814351a251215095a853a891a851a850a8))).map Grid.toRows)
private def box17503_11_gram1408_run8 : Option (Grid 11) := box17503_11_gram1408_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1408_run8_eq : (box17503_11_gram1408_run0.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a25150212130321064a995a832a8659882a58295a285a943504392a14351a2514031215095a893a88295a943504375a154a192a1938190814351a251215095a853a891a851a850a8)) = box17503_11_gram1408_run8 := by decide +kernel

private def box17503_11_gram1408_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1408_run8.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a25150212130321064a995a832a8659882a58295a285a943504392a14351a2514031215095a893a88295a943504375a154a192a193819081))).map Grid.toRows)
private def box17503_11_gram1408_run16 : Option (Grid 11) := box17503_11_gram1408_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1408_run16_eq : (box17503_11_gram1408_run8.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a25150212130321064a995a832a8659882a58295a285a943504392a14351a2514031215095a893a88295a943504375a154a192a193819081)) = box17503_11_gram1408_run16 := by decide +kernel

private def box17503_11_gram1408_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1408_run16.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a25150212130321064a995a832a8659882a58295a285a943504392a14351a2514031215095a893a8))).map Grid.toRows)
private def box17503_11_gram1408_run24 : Option (Grid 11) := box17503_11_gram1408_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1408_run24_eq : (box17503_11_gram1408_run16.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a25150212130321064a995a832a8659882a58295a285a943504392a14351a2514031215095a893a8)) = box17503_11_gram1408_run24 := by decide +kernel

private def box17503_11_gram1408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1408_run24.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a25150212130321064a995a832a8659882a58295a285a943))).map Grid.toRows)
private def box17503_11_gram1408_run32 : Option (Grid 11) := box17503_11_gram1408_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1408_run32_eq : (box17503_11_gram1408_run24.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a25150212130321064a995a832a8659882a58295a285a943)) = box17503_11_gram1408_run32 := by decide +kernel

private def box17503_11_gram1408_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1408_run32.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a251502121303210))).map Grid.toRows)
private def box17503_11_gram1408_run40 : Option (Grid 11) := box17503_11_gram1408_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1408_run40_eq : (box17503_11_gram1408_run32.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a251502121303210)) = box17503_11_gram1408_run40 := by decide +kernel

private def box17503_11_gram1408_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1408_run40.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a58295))).map Grid.toRows)
private def box17503_11_gram1408_run48 : Option (Grid 11) := box17503_11_gram1408_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1408_run48_eq : (box17503_11_gram1408_run40.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a58295)) = box17503_11_gram1408_run48 := by decide +kernel

private def box17503_11_gram1408_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1408_run48.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a19081a27172616351a2517251a9418231))).map Grid.toRows)
private def box17503_11_gram1408_run56 : Option (Grid 11) := box17503_11_gram1408_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1408_run56_eq : (box17503_11_gram1408_run48.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a19081a27172616351a2517251a9418231)) = box17503_11_gram1408_run56 := by decide +kernel

private def box17503_11_gram1408_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1408_run56.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a1))).map Grid.toRows)
private def box17503_11_gram1408_run64 : Option (Grid 11) := box17503_11_gram1408_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1408_run64_eq : (box17503_11_gram1408_run56.bind (run row17503Orientation.signs 8 0x10737063719270926092608263729762865292a1)) = box17503_11_gram1408_run64 := by decide +kernel

private def box17503_11_gram1408_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1408_run64.bind (run row17503Orientation.signs 2 0x10737063))).map Grid.toRows)
private def box17503_11_gram1408_run72 : Option (Grid 11) := box17503_11_gram1408_run72Rows.map Grid.ofRows
private theorem box17503_11_gram1408_run72_eq : (box17503_11_gram1408_run64.bind (run row17503Orientation.signs 2 0x10737063)) = box17503_11_gram1408_run72 := by decide +kernel

private theorem box17503_11_gram1408_run : box17503_11_gram1407_left.bind (run row17503Orientation.signs 74 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a25150212130321064a995a832a8659882a58295a285a943504392a14351a2514031215095a893a88295a943504375a154a192a1938190814351a251215095a853a891a851a850a886a7a2857183a94387a140a1a381a081) = box17503_11_gram1408_run72 :=
  run_from_eq row17503Orientation.signs 8 66 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a25150212130321064a995a832a8659882a58295a285a943504392a14351a2514031215095a893a88295a943504375a154a192a1938190814351a251215095a853a891a851a850a886a7a2857183a94387a140a1a381a081 box17503_11_gram1408_run0_eq (run_from_eq row17503Orientation.signs 8 58 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a25150212130321064a995a832a8659882a58295a285a943504392a14351a2514031215095a893a88295a943504375a154a192a1938190814351a251215095a853a891a851a850a8 box17503_11_gram1408_run8_eq (run_from_eq row17503Orientation.signs 8 50 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a25150212130321064a995a832a8659882a58295a285a943504392a14351a2514031215095a893a88295a943504375a154a192a193819081 box17503_11_gram1408_run16_eq (run_from_eq row17503Orientation.signs 8 42 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a25150212130321064a995a832a8659882a58295a285a943504392a14351a2514031215095a893a8 box17503_11_gram1408_run24_eq (run_from_eq row17503Orientation.signs 8 34 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a25150212130321064a995a832a8659882a58295a285a943 box17503_11_gram1408_run32_eq (run_from_eq row17503Orientation.signs 8 26 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a251502121303210 box17503_11_gram1408_run40_eq (run_from_eq row17503Orientation.signs 8 18 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a58295 box17503_11_gram1408_run48_eq (run_from_eq row17503Orientation.signs 8 10 0x10737063719270926092608263729762865292a19081a27172616351a2517251a9418231 box17503_11_gram1408_run56_eq (run_from_eq row17503Orientation.signs 8 2 0x10737063719270926092608263729762865292a1 box17503_11_gram1408_run64_eq (box17503_11_gram1408_run72_eq)))))))))

def box17503_11_gram1408 : Tree 11 := .close 74 0x10737063719270926092608263729762865292a19081a27172616351a2517251a94182316521918021306120321032a882a5829561949052605292a1a25150212130321064a995a832a8659882a58295a285a943504392a14351a2514031215095a893a88295a943504375a154a192a1938190814351a251215095a853a891a851a850a886a7a2857183a94387a140a1a381a081
private theorem box17503_11_gram1408_checked : box17503_11_gram1408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1407_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1408_run (by decide +kernel)

private def box17503_11_gram1409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1407_right.bind (run row17503Orientation.signs 8 0x6054609250929052605292a190a1a251a04165215021918021306120321032a865985098409882a58295a2856194905292a1a25150212130321064a995a832a882a58295a94392a143819081a25121a095a893a851a850a8a28584a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1409_run0 : Option (Grid 11) := box17503_11_gram1409_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1409_run0_eq : (box17503_11_gram1407_right.bind (run row17503Orientation.signs 8 0x6054609250929052605292a190a1a251a04165215021918021306120321032a865985098409882a58295a2856194905292a1a25150212130321064a995a832a882a58295a94392a143819081a25121a095a893a851a850a8a28584a140a1a381a081)) = box17503_11_gram1409_run0 := by decide +kernel

private def box17503_11_gram1409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1409_run0.bind (run row17503Orientation.signs 8 0x6054609250929052605292a190a1a251a04165215021918021306120321032a865985098409882a58295a2856194905292a1a25150212130321064a995a832a882a58295a94392a143819081a25121a095a8))).map Grid.toRows)
private def box17503_11_gram1409_run8 : Option (Grid 11) := box17503_11_gram1409_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1409_run8_eq : (box17503_11_gram1409_run0.bind (run row17503Orientation.signs 8 0x6054609250929052605292a190a1a251a04165215021918021306120321032a865985098409882a58295a2856194905292a1a25150212130321064a995a832a882a58295a94392a143819081a25121a095a8)) = box17503_11_gram1409_run8 := by decide +kernel

private def box17503_11_gram1409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1409_run8.bind (run row17503Orientation.signs 8 0x6054609250929052605292a190a1a251a04165215021918021306120321032a865985098409882a58295a2856194905292a1a25150212130321064a995a832a882a5))).map Grid.toRows)
private def box17503_11_gram1409_run16 : Option (Grid 11) := box17503_11_gram1409_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1409_run16_eq : (box17503_11_gram1409_run8.bind (run row17503Orientation.signs 8 0x6054609250929052605292a190a1a251a04165215021918021306120321032a865985098409882a58295a2856194905292a1a25150212130321064a995a832a882a5)) = box17503_11_gram1409_run16 := by decide +kernel

private def box17503_11_gram1409_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1409_run16.bind (run row17503Orientation.signs 8 0x6054609250929052605292a190a1a251a04165215021918021306120321032a865985098409882a58295a2856194905292a1))).map Grid.toRows)
private def box17503_11_gram1409_run24 : Option (Grid 11) := box17503_11_gram1409_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1409_run24_eq : (box17503_11_gram1409_run16.bind (run row17503Orientation.signs 8 0x6054609250929052605292a190a1a251a04165215021918021306120321032a865985098409882a58295a2856194905292a1)) = box17503_11_gram1409_run24 := by decide +kernel

private def box17503_11_gram1409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1409_run24.bind (run row17503Orientation.signs 8 0x6054609250929052605292a190a1a251a04165215021918021306120321032a86598))).map Grid.toRows)
private def box17503_11_gram1409_run32 : Option (Grid 11) := box17503_11_gram1409_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1409_run32_eq : (box17503_11_gram1409_run24.bind (run row17503Orientation.signs 8 0x6054609250929052605292a190a1a251a04165215021918021306120321032a86598)) = box17503_11_gram1409_run32 := by decide +kernel

private def box17503_11_gram1409_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1409_run32.bind (run row17503Orientation.signs 8 0x6054609250929052605292a190a1a251a041))).map Grid.toRows)
private def box17503_11_gram1409_run40 : Option (Grid 11) := box17503_11_gram1409_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1409_run40_eq : (box17503_11_gram1409_run32.bind (run row17503Orientation.signs 8 0x6054609250929052605292a190a1a251a041)) = box17503_11_gram1409_run40 := by decide +kernel

private def box17503_11_gram1409_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1409_run40.bind (run row17503Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17503_11_gram1409_run48 : Option (Grid 11) := box17503_11_gram1409_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1409_run48_eq : (box17503_11_gram1409_run40.bind (run row17503Orientation.signs 1 0x6054)) = box17503_11_gram1409_run48 := by decide +kernel

private theorem box17503_11_gram1409_run : box17503_11_gram1407_right.bind (run row17503Orientation.signs 49 0x6054609250929052605292a190a1a251a04165215021918021306120321032a865985098409882a58295a2856194905292a1a25150212130321064a995a832a882a58295a94392a143819081a25121a095a893a851a850a8a28584a140a1a381a081) = box17503_11_gram1409_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x6054609250929052605292a190a1a251a04165215021918021306120321032a865985098409882a58295a2856194905292a1a25150212130321064a995a832a882a58295a94392a143819081a25121a095a893a851a850a8a28584a140a1a381a081 box17503_11_gram1409_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x6054609250929052605292a190a1a251a04165215021918021306120321032a865985098409882a58295a2856194905292a1a25150212130321064a995a832a882a58295a94392a143819081a25121a095a8 box17503_11_gram1409_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x6054609250929052605292a190a1a251a04165215021918021306120321032a865985098409882a58295a2856194905292a1a25150212130321064a995a832a882a5 box17503_11_gram1409_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x6054609250929052605292a190a1a251a04165215021918021306120321032a865985098409882a58295a2856194905292a1 box17503_11_gram1409_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x6054609250929052605292a190a1a251a04165215021918021306120321032a86598 box17503_11_gram1409_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x6054609250929052605292a190a1a251a041 box17503_11_gram1409_run40_eq (box17503_11_gram1409_run48_eq))))))

def box17503_11_gram1409 : Tree 11 := .close 49 0x6054609250929052605292a190a1a251a04165215021918021306120321032a865985098409882a58295a2856194905292a1a25150212130321064a995a832a882a58295a94392a143819081a25121a095a893a851a850a8a28584a140a1a381a081
private theorem box17503_11_gram1409_checked : box17503_11_gram1409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1407_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1409_run (by decide +kernel)

def box17503_11_gram1407 : Tree 11 := .split 20 0x829592a1a25121505043403195a854a193814381a94153a891a851a891a451a484a140a1a381a081 8 10 (-80851118693625) box17503_11_gram1408 box17503_11_gram1409
private theorem box17503_11_gram1407_checked : box17503_11_gram1407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1403_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1407_run box17503_11_gram1407_left_eq box17503_11_gram1407_right_eq box17503_11_gram1408_checked box17503_11_gram1409_checked

def box17503_11_gram1403 : Tree 11 := .split 4 0x9543938143818031 1 10 (130756380179380) box17503_11_gram1404 box17503_11_gram1407
private theorem box17503_11_gram1403_checked : box17503_11_gram1403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1402_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1403_run box17503_11_gram1403_left_eq box17503_11_gram1403_right_eq box17503_11_gram1404_checked box17503_11_gram1407_checked

private def box17503_11_gram1410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1402_right.bind (run row17503Orientation.signs 6 0x91a895434381a08184318031))).map Grid.toRows)
private def box17503_11_gram1410_run0 : Option (Grid 11) := box17503_11_gram1410_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1410_run0_eq : (box17503_11_gram1402_right.bind (run row17503Orientation.signs 6 0x91a895434381a08184318031)) = box17503_11_gram1410_run0 := by decide +kernel

private theorem box17503_11_gram1410_run : box17503_11_gram1402_right.bind (run row17503Orientation.signs 6 0x91a895434381a08184318031) = box17503_11_gram1410_run0 :=
  box17503_11_gram1410_run0_eq

private def box17503_11_gram1410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1410_run0 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram1410_left : Option (Grid 11) := box17503_11_gram1410_leftRows.map Grid.ofRows
private theorem box17503_11_gram1410_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1410_run0 0 0 1 10 (130756380179380) false = box17503_11_gram1410_left := by decide +kernel

private def box17503_11_gram1410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1410_run0 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram1410_right : Option (Grid 11) := box17503_11_gram1410_rightRows.map Grid.ofRows
private theorem box17503_11_gram1410_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1410_run0 0 0 1 10 (130756380179380) true = box17503_11_gram1410_right := by decide +kernel

private def box17503_11_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1410_left.bind (run row17503Orientation.signs 8 0x8295a28592a132108295a28592a1a25121508295a285504392a1a251403121508295504392a14351a25140312150504354a1435164a995a853a851a840a1a381a941a031))).map Grid.toRows)
private def box17503_11_gram1411_run0 : Option (Grid 11) := box17503_11_gram1411_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1411_run0_eq : (box17503_11_gram1410_left.bind (run row17503Orientation.signs 8 0x8295a28592a132108295a28592a1a25121508295a285504392a1a251403121508295504392a14351a25140312150504354a1435164a995a853a851a840a1a381a941a031)) = box17503_11_gram1411_run0 := by decide +kernel

private def box17503_11_gram1411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1411_run0.bind (run row17503Orientation.signs 8 0x8295a28592a132108295a28592a1a25121508295a285504392a1a251403121508295504392a14351a25140312150504354a14351))).map Grid.toRows)
private def box17503_11_gram1411_run8 : Option (Grid 11) := box17503_11_gram1411_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1411_run8_eq : (box17503_11_gram1411_run0.bind (run row17503Orientation.signs 8 0x8295a28592a132108295a28592a1a25121508295a285504392a1a251403121508295504392a14351a25140312150504354a14351)) = box17503_11_gram1411_run8 := by decide +kernel

private def box17503_11_gram1411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1411_run8.bind (run row17503Orientation.signs 8 0x8295a28592a132108295a28592a1a25121508295a285504392a1a2514031215082955043))).map Grid.toRows)
private def box17503_11_gram1411_run16 : Option (Grid 11) := box17503_11_gram1411_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1411_run16_eq : (box17503_11_gram1411_run8.bind (run row17503Orientation.signs 8 0x8295a28592a132108295a28592a1a25121508295a285504392a1a2514031215082955043)) = box17503_11_gram1411_run16 := by decide +kernel

private def box17503_11_gram1411_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1411_run16.bind (run row17503Orientation.signs 8 0x8295a28592a132108295a28592a1a25121508295))).map Grid.toRows)
private def box17503_11_gram1411_run24 : Option (Grid 11) := box17503_11_gram1411_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1411_run24_eq : (box17503_11_gram1411_run16.bind (run row17503Orientation.signs 8 0x8295a28592a132108295a28592a1a25121508295)) = box17503_11_gram1411_run24 := by decide +kernel

private def box17503_11_gram1411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1411_run24.bind (run row17503Orientation.signs 2 0x8295a285))).map Grid.toRows)
private def box17503_11_gram1411_run32 : Option (Grid 11) := box17503_11_gram1411_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1411_run32_eq : (box17503_11_gram1411_run24.bind (run row17503Orientation.signs 2 0x8295a285)) = box17503_11_gram1411_run32 := by decide +kernel

private theorem box17503_11_gram1411_run : box17503_11_gram1410_left.bind (run row17503Orientation.signs 34 0x8295a28592a132108295a28592a1a25121508295a285504392a1a251403121508295504392a14351a25140312150504354a1435164a995a853a851a840a1a381a941a031) = box17503_11_gram1411_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x8295a28592a132108295a28592a1a25121508295a285504392a1a251403121508295504392a14351a25140312150504354a1435164a995a853a851a840a1a381a941a031 box17503_11_gram1411_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x8295a28592a132108295a28592a1a25121508295a285504392a1a251403121508295504392a14351a25140312150504354a14351 box17503_11_gram1411_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x8295a28592a132108295a28592a1a25121508295a285504392a1a2514031215082955043 box17503_11_gram1411_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8295a28592a132108295a28592a1a25121508295 box17503_11_gram1411_run24_eq (box17503_11_gram1411_run32_eq))))

private def box17503_11_gram1411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1411_run32 0 0 8 10 (-80851118693625) false).map Grid.toRows)
private def box17503_11_gram1411_left : Option (Grid 11) := box17503_11_gram1411_leftRows.map Grid.ofRows
private theorem box17503_11_gram1411_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1411_run32 0 0 8 10 (-80851118693625) false = box17503_11_gram1411_left := by decide +kernel

private def box17503_11_gram1411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1411_run32 0 0 8 10 (-80851118693625) true).map Grid.toRows)
private def box17503_11_gram1411_right : Option (Grid 11) := box17503_11_gram1411_rightRows.map Grid.ofRows
private theorem box17503_11_gram1411_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1411_run32 0 0 8 10 (-80851118693625) true = box17503_11_gram1411_right := by decide +kernel

private def box17503_11_gram1412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1411_left.bind (run row17503Orientation.signs 8 0x321021943254429392a142a1a2512130321093a842513251a941213053a832a891a851a8a381))).map Grid.toRows)
private def box17503_11_gram1412_run0 : Option (Grid 11) := box17503_11_gram1412_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1412_run0_eq : (box17503_11_gram1411_left.bind (run row17503Orientation.signs 8 0x321021943254429392a142a1a2512130321093a842513251a941213053a832a891a851a8a381)) = box17503_11_gram1412_run0 := by decide +kernel

private def box17503_11_gram1412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1412_run0.bind (run row17503Orientation.signs 8 0x321021943254429392a142a1a2512130321093a84251))).map Grid.toRows)
private def box17503_11_gram1412_run8 : Option (Grid 11) := box17503_11_gram1412_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1412_run8_eq : (box17503_11_gram1412_run0.bind (run row17503Orientation.signs 8 0x321021943254429392a142a1a2512130321093a84251)) = box17503_11_gram1412_run8 := by decide +kernel

private def box17503_11_gram1412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1412_run8.bind (run row17503Orientation.signs 3 0x321021943254))).map Grid.toRows)
private def box17503_11_gram1412_run16 : Option (Grid 11) := box17503_11_gram1412_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1412_run16_eq : (box17503_11_gram1412_run8.bind (run row17503Orientation.signs 3 0x321021943254)) = box17503_11_gram1412_run16 := by decide +kernel

private theorem box17503_11_gram1412_run : box17503_11_gram1411_left.bind (run row17503Orientation.signs 19 0x321021943254429392a142a1a2512130321093a842513251a941213053a832a891a851a8a381) = box17503_11_gram1412_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321021943254429392a142a1a2512130321093a842513251a941213053a832a891a851a8a381 box17503_11_gram1412_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321021943254429392a142a1a2512130321093a84251 box17503_11_gram1412_run8_eq (box17503_11_gram1412_run16_eq))

def box17503_11_gram1412 : Tree 11 := .close 19 0x321021943254429392a142a1a2512130321093a842513251a941213053a832a891a851a8a381
private theorem box17503_11_gram1412_checked : box17503_11_gram1412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1411_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1412_run (by decide +kernel)

private def box17503_11_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1411_right.bind (run row17503Orientation.signs 8 0xa941a9219280823091302130a210321082a9a09882a532544293a943905292a14351a25150212130321095a893a832a8429682a58295a285a943504354a192a190814351a251213095a893a853a832a851a882a58295a28592a1a381))).map Grid.toRows)
private def box17503_11_gram1413_run0 : Option (Grid 11) := box17503_11_gram1413_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1413_run0_eq : (box17503_11_gram1411_right.bind (run row17503Orientation.signs 8 0xa941a9219280823091302130a210321082a9a09882a532544293a943905292a14351a25150212130321095a893a832a8429682a58295a285a943504354a192a190814351a251213095a893a853a832a851a882a58295a28592a1a381)) = box17503_11_gram1413_run0 := by decide +kernel

private def box17503_11_gram1413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1413_run0.bind (run row17503Orientation.signs 8 0xa941a9219280823091302130a210321082a9a09882a532544293a943905292a14351a25150212130321095a893a832a8429682a58295a285a943504354a192a190814351a251213095a893a8))).map Grid.toRows)
private def box17503_11_gram1413_run8 : Option (Grid 11) := box17503_11_gram1413_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1413_run8_eq : (box17503_11_gram1413_run0.bind (run row17503Orientation.signs 8 0xa941a9219280823091302130a210321082a9a09882a532544293a943905292a14351a25150212130321095a893a832a8429682a58295a285a943504354a192a190814351a251213095a893a8)) = box17503_11_gram1413_run8 := by decide +kernel

private def box17503_11_gram1413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1413_run8.bind (run row17503Orientation.signs 8 0xa941a9219280823091302130a210321082a9a09882a532544293a943905292a14351a25150212130321095a893a832a8429682a58295a285a9435043))).map Grid.toRows)
private def box17503_11_gram1413_run16 : Option (Grid 11) := box17503_11_gram1413_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1413_run16_eq : (box17503_11_gram1413_run8.bind (run row17503Orientation.signs 8 0xa941a9219280823091302130a210321082a9a09882a532544293a943905292a14351a25150212130321095a893a832a8429682a58295a285a9435043)) = box17503_11_gram1413_run16 := by decide +kernel

private def box17503_11_gram1413_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1413_run16.bind (run row17503Orientation.signs 8 0xa941a9219280823091302130a210321082a9a09882a532544293a943905292a14351a25150212130321095a8))).map Grid.toRows)
private def box17503_11_gram1413_run24 : Option (Grid 11) := box17503_11_gram1413_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1413_run24_eq : (box17503_11_gram1413_run16.bind (run row17503Orientation.signs 8 0xa941a9219280823091302130a210321082a9a09882a532544293a943905292a14351a25150212130321095a8)) = box17503_11_gram1413_run24 := by decide +kernel

private def box17503_11_gram1413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1413_run24.bind (run row17503Orientation.signs 8 0xa941a9219280823091302130a210321082a9a09882a532544293a943))).map Grid.toRows)
private def box17503_11_gram1413_run32 : Option (Grid 11) := box17503_11_gram1413_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1413_run32_eq : (box17503_11_gram1413_run24.bind (run row17503Orientation.signs 8 0xa941a9219280823091302130a210321082a9a09882a532544293a943)) = box17503_11_gram1413_run32 := by decide +kernel

private def box17503_11_gram1413_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1413_run32.bind (run row17503Orientation.signs 6 0xa941a9219280823091302130))).map Grid.toRows)
private def box17503_11_gram1413_run40 : Option (Grid 11) := box17503_11_gram1413_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1413_run40_eq : (box17503_11_gram1413_run32.bind (run row17503Orientation.signs 6 0xa941a9219280823091302130)) = box17503_11_gram1413_run40 := by decide +kernel

private theorem box17503_11_gram1413_run : box17503_11_gram1411_right.bind (run row17503Orientation.signs 46 0xa941a9219280823091302130a210321082a9a09882a532544293a943905292a14351a25150212130321095a893a832a8429682a58295a285a943504354a192a190814351a251213095a893a853a832a851a882a58295a28592a1a381) = box17503_11_gram1413_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0xa941a9219280823091302130a210321082a9a09882a532544293a943905292a14351a25150212130321095a893a832a8429682a58295a285a943504354a192a190814351a251213095a893a853a832a851a882a58295a28592a1a381 box17503_11_gram1413_run0_eq (run_from_eq row17503Orientation.signs 8 30 0xa941a9219280823091302130a210321082a9a09882a532544293a943905292a14351a25150212130321095a893a832a8429682a58295a285a943504354a192a190814351a251213095a893a8 box17503_11_gram1413_run8_eq (run_from_eq row17503Orientation.signs 8 22 0xa941a9219280823091302130a210321082a9a09882a532544293a943905292a14351a25150212130321095a893a832a8429682a58295a285a9435043 box17503_11_gram1413_run16_eq (run_from_eq row17503Orientation.signs 8 14 0xa941a9219280823091302130a210321082a9a09882a532544293a943905292a14351a25150212130321095a8 box17503_11_gram1413_run24_eq (run_from_eq row17503Orientation.signs 8 6 0xa941a9219280823091302130a210321082a9a09882a532544293a943 box17503_11_gram1413_run32_eq (box17503_11_gram1413_run40_eq)))))

def box17503_11_gram1413 : Tree 11 := .close 46 0xa941a9219280823091302130a210321082a9a09882a532544293a943905292a14351a25150212130321095a893a832a8429682a58295a285a943504354a192a190814351a251213095a893a853a832a851a882a58295a28592a1a381
private theorem box17503_11_gram1413_checked : box17503_11_gram1413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1411_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1413_run (by decide +kernel)

def box17503_11_gram1411 : Tree 11 := .split 34 0x8295a28592a132108295a28592a1a25121508295a285504392a1a251403121508295504392a14351a25140312150504354a1435164a995a853a851a840a1a381a941a031 8 10 (-80851118693625) box17503_11_gram1412 box17503_11_gram1413
private theorem box17503_11_gram1411_checked : box17503_11_gram1411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1410_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1411_run box17503_11_gram1411_left_eq box17503_11_gram1411_right_eq box17503_11_gram1412_checked box17503_11_gram1413_checked

private def box17503_11_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1410_right.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a1a2515021213064a995a8329592a19381a251a9412150a21095a853a891a851a850a891a451a4504340a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1414_run0 : Option (Grid 11) := box17503_11_gram1414_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1414_run0_eq : (box17503_11_gram1410_right.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a1a2515021213064a995a8329592a19381a251a9412150a21095a853a891a851a850a891a451a4504340a1a381a081a941)) = box17503_11_gram1414_run0 := by decide +kernel

private def box17503_11_gram1414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1414_run0.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a1a2515021213064a995a8329592a19381a251a9412150a21095a853a891a851a8))).map Grid.toRows)
private def box17503_11_gram1414_run8 : Option (Grid 11) := box17503_11_gram1414_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1414_run8_eq : (box17503_11_gram1414_run0.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a1a2515021213064a995a8329592a19381a251a9412150a21095a853a891a851a8)) = box17503_11_gram1414_run8 := by decide +kernel

private def box17503_11_gram1414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1414_run8.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a1a2515021213064a995a8329592a19381))).map Grid.toRows)
private def box17503_11_gram1414_run16 : Option (Grid 11) := box17503_11_gram1414_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1414_run16_eq : (box17503_11_gram1414_run8.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a1a2515021213064a995a8329592a19381)) = box17503_11_gram1414_run16 := by decide +kernel

private def box17503_11_gram1414_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1414_run16.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a1))).map Grid.toRows)
private def box17503_11_gram1414_run24 : Option (Grid 11) := box17503_11_gram1414_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1414_run24_eq : (box17503_11_gram1414_run16.bind (run row17503Orientation.signs 8 0xa291a251a941a24191802130321032a8429682a58295905292a1)) = box17503_11_gram1414_run24 := by decide +kernel

private def box17503_11_gram1414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1414_run24.bind (run row17503Orientation.signs 5 0xa291a251a941a2419180))).map Grid.toRows)
private def box17503_11_gram1414_run32 : Option (Grid 11) := box17503_11_gram1414_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1414_run32_eq : (box17503_11_gram1414_run24.bind (run row17503Orientation.signs 5 0xa291a251a941a2419180)) = box17503_11_gram1414_run32 := by decide +kernel

private theorem box17503_11_gram1414_run : box17503_11_gram1410_right.bind (run row17503Orientation.signs 37 0xa291a251a941a24191802130321032a8429682a58295905292a1a2515021213064a995a8329592a19381a251a9412150a21095a853a891a851a850a891a451a4504340a1a381a081a941) = box17503_11_gram1414_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa291a251a941a24191802130321032a8429682a58295905292a1a2515021213064a995a8329592a19381a251a9412150a21095a853a891a851a850a891a451a4504340a1a381a081a941 box17503_11_gram1414_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa291a251a941a24191802130321032a8429682a58295905292a1a2515021213064a995a8329592a19381a251a9412150a21095a853a891a851a8 box17503_11_gram1414_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa291a251a941a24191802130321032a8429682a58295905292a1a2515021213064a995a8329592a19381 box17503_11_gram1414_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa291a251a941a24191802130321032a8429682a58295905292a1 box17503_11_gram1414_run24_eq (box17503_11_gram1414_run32_eq))))

def box17503_11_gram1414 : Tree 11 := .close 37 0xa291a251a941a24191802130321032a8429682a58295905292a1a2515021213064a995a8329592a19381a251a9412150a21095a853a891a851a850a891a451a4504340a1a381a081a941
private theorem box17503_11_gram1414_checked : box17503_11_gram1414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1410_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1414_run (by decide +kernel)

def box17503_11_gram1410 : Tree 11 := .split 6 0x91a895434381a08184318031 1 10 (130756380179380) box17503_11_gram1411 box17503_11_gram1414
private theorem box17503_11_gram1410_checked : box17503_11_gram1410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1402_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1410_run box17503_11_gram1410_left_eq box17503_11_gram1410_right_eq box17503_11_gram1411_checked box17503_11_gram1414_checked

def box17503_11_gram1402 : Tree 11 := .split 3 0x903154a153a8 1 8 (187267179800668) box17503_11_gram1403 box17503_11_gram1410
private theorem box17503_11_gram1402_checked : box17503_11_gram1402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1394_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1402_run box17503_11_gram1402_left_eq box17503_11_gram1402_right_eq box17503_11_gram1403_checked box17503_11_gram1410_checked

def box17503_11_gram1394 : Tree 11 := .split 0 0x0 8 10 (-87089276379344) box17503_11_gram1395 box17503_11_gram1402
theorem box17503_11_gram1394_checked : box17503_11_gram1394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1393_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1394_run box17503_11_gram1394_left_eq box17503_11_gram1394_right_eq box17503_11_gram1395_checked box17503_11_gram1402_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
