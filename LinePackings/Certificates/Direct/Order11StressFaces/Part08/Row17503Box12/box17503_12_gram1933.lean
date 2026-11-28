module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1932_left.bind (run row17503Orientation.signs 7 0x91a4a941904191a891a487a140a1))).map Grid.toRows)
private def box17503_12_gram1933_run0 : Option (Grid 11) := box17503_12_gram1933_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1933_run0_eq : (box17503_12_gram1932_left.bind (run row17503Orientation.signs 7 0x91a4a941904191a891a487a140a1)) = box17503_12_gram1933_run0 := by decide +kernel

private theorem box17503_12_gram1933_run : box17503_12_gram1932_left.bind (run row17503Orientation.signs 7 0x91a4a941904191a891a487a140a1) = box17503_12_gram1933_run0 :=
  box17503_12_gram1933_run0_eq

private def box17503_12_gram1933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1933_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram1933_left : Option (Grid 11) := box17503_12_gram1933_leftRows.map Grid.ofRows
private theorem box17503_12_gram1933_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1933_run0 0 0 1 8 (175674654394200) false = box17503_12_gram1933_left := by decide +kernel

private def box17503_12_gram1933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1933_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram1933_right : Option (Grid 11) := box17503_12_gram1933_rightRows.map Grid.ofRows
private theorem box17503_12_gram1933_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1933_run0 0 0 1 8 (175674654394200) true = box17503_12_gram1933_right := by decide +kernel

private def box17503_12_gram1934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1933_left.bind (run row17503Orientation.signs 5 0x51a451987183a0818031))).map Grid.toRows)
private def box17503_12_gram1934_run0 : Option (Grid 11) := box17503_12_gram1934_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1934_run0_eq : (box17503_12_gram1933_left.bind (run row17503Orientation.signs 5 0x51a451987183a0818031)) = box17503_12_gram1934_run0 := by decide +kernel

private theorem box17503_12_gram1934_run : box17503_12_gram1933_left.bind (run row17503Orientation.signs 5 0x51a451987183a0818031) = box17503_12_gram1934_run0 :=
  box17503_12_gram1934_run0_eq

private def box17503_12_gram1934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1934_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram1934_left : Option (Grid 11) := box17503_12_gram1934_leftRows.map Grid.ofRows
private theorem box17503_12_gram1934_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1934_run0 0 0 1 10 (162524551325042) false = box17503_12_gram1934_left := by decide +kernel

private def box17503_12_gram1934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1934_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram1934_right : Option (Grid 11) := box17503_12_gram1934_rightRows.map Grid.ofRows
private theorem box17503_12_gram1934_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1934_run0 0 0 1 10 (162524551325042) true = box17503_12_gram1934_right := by decide +kernel

private def box17503_12_gram1935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1934_left.bind (run row17503Orientation.signs 8 0x9543438184919381503153a884a154a140a1a371a031))).map Grid.toRows)
private def box17503_12_gram1935_run0 : Option (Grid 11) := box17503_12_gram1935_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1935_run0_eq : (box17503_12_gram1934_left.bind (run row17503Orientation.signs 8 0x9543438184919381503153a884a154a140a1a371a031)) = box17503_12_gram1935_run0 := by decide +kernel

private def box17503_12_gram1935_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1935_run0.bind (run row17503Orientation.signs 3 0x954343818491))).map Grid.toRows)
private def box17503_12_gram1935_run8 : Option (Grid 11) := box17503_12_gram1935_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1935_run8_eq : (box17503_12_gram1935_run0.bind (run row17503Orientation.signs 3 0x954343818491)) = box17503_12_gram1935_run8 := by decide +kernel

private theorem box17503_12_gram1935_run : box17503_12_gram1934_left.bind (run row17503Orientation.signs 11 0x9543438184919381503153a884a154a140a1a371a031) = box17503_12_gram1935_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9543438184919381503153a884a154a140a1a371a031 box17503_12_gram1935_run0_eq (box17503_12_gram1935_run8_eq)

private def box17503_12_gram1935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1935_run8 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1935_left : Option (Grid 11) := box17503_12_gram1935_leftRows.map Grid.ofRows
private theorem box17503_12_gram1935_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1935_run8 0 0 8 10 (-87961694398549) false = box17503_12_gram1935_left := by decide +kernel

private def box17503_12_gram1935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1935_run8 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1935_right : Option (Grid 11) := box17503_12_gram1935_rightRows.map Grid.ofRows
private theorem box17503_12_gram1935_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1935_run8 0 0 8 10 (-87961694398549) true = box17503_12_gram1935_right := by decide +kernel

private def box17503_12_gram1936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1935_left.bind (run row17503Orientation.signs 8 0x95a891a46194a941903164a991a4a94191a861a891a4718387a1a981))).map Grid.toRows)
private def box17503_12_gram1936_run0 : Option (Grid 11) := box17503_12_gram1936_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1936_run0_eq : (box17503_12_gram1935_left.bind (run row17503Orientation.signs 8 0x95a891a46194a941903164a991a4a94191a861a891a4718387a1a981)) = box17503_12_gram1936_run0 := by decide +kernel

private def box17503_12_gram1936_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1936_run0.bind (run row17503Orientation.signs 6 0x95a891a46194a941903164a9))).map Grid.toRows)
private def box17503_12_gram1936_run8 : Option (Grid 11) := box17503_12_gram1936_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1936_run8_eq : (box17503_12_gram1936_run0.bind (run row17503Orientation.signs 6 0x95a891a46194a941903164a9)) = box17503_12_gram1936_run8 := by decide +kernel

private theorem box17503_12_gram1936_run : box17503_12_gram1935_left.bind (run row17503Orientation.signs 14 0x95a891a46194a941903164a991a4a94191a861a891a4718387a1a981) = box17503_12_gram1936_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x95a891a46194a941903164a991a4a94191a861a891a4718387a1a981 box17503_12_gram1936_run0_eq (box17503_12_gram1936_run8_eq)

private def box17503_12_gram1936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1936_run8 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1936_left : Option (Grid 11) := box17503_12_gram1936_leftRows.map Grid.ofRows
private theorem box17503_12_gram1936_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1936_run8 0 0 1 8 (163608991697155) false = box17503_12_gram1936_left := by decide +kernel

private def box17503_12_gram1936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1936_run8 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1936_right : Option (Grid 11) := box17503_12_gram1936_rightRows.map Grid.ofRows
private theorem box17503_12_gram1936_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1936_run8 0 0 1 8 (163608991697155) true = box17503_12_gram1936_right := by decide +kernel

private def box17503_12_gram1937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1936_left.bind (run row17503Orientation.signs 8 0x20a5a085a0925092504292a19081a251a941a241918021808240213032104296905292a1a251425164802130321082953295608454a3605292a143818671a251215053a850a865985198718384a18491a3819381a081908186718031))).map Grid.toRows)
private def box17503_12_gram1937_run0 : Option (Grid 11) := box17503_12_gram1937_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1937_run0_eq : (box17503_12_gram1936_left.bind (run row17503Orientation.signs 8 0x20a5a085a0925092504292a19081a251a941a241918021808240213032104296905292a1a251425164802130321082953295608454a3605292a143818671a251215053a850a865985198718384a18491a3819381a081908186718031)) = box17503_12_gram1937_run0 := by decide +kernel

private def box17503_12_gram1937_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1937_run0.bind (run row17503Orientation.signs 8 0x20a5a085a0925092504292a19081a251a941a241918021808240213032104296905292a1a251425164802130321082953295608454a3605292a143818671a251215053a850a8659851987183))).map Grid.toRows)
private def box17503_12_gram1937_run8 : Option (Grid 11) := box17503_12_gram1937_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1937_run8_eq : (box17503_12_gram1937_run0.bind (run row17503Orientation.signs 8 0x20a5a085a0925092504292a19081a251a941a241918021808240213032104296905292a1a251425164802130321082953295608454a3605292a143818671a251215053a850a8659851987183)) = box17503_12_gram1937_run8 := by decide +kernel

private def box17503_12_gram1937_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1937_run8.bind (run row17503Orientation.signs 8 0x20a5a085a0925092504292a19081a251a941a241918021808240213032104296905292a1a251425164802130321082953295608454a3605292a14381))).map Grid.toRows)
private def box17503_12_gram1937_run16 : Option (Grid 11) := box17503_12_gram1937_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1937_run16_eq : (box17503_12_gram1937_run8.bind (run row17503Orientation.signs 8 0x20a5a085a0925092504292a19081a251a941a241918021808240213032104296905292a1a251425164802130321082953295608454a3605292a14381)) = box17503_12_gram1937_run16 := by decide +kernel

private def box17503_12_gram1937_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1937_run16.bind (run row17503Orientation.signs 8 0x20a5a085a0925092504292a19081a251a941a241918021808240213032104296905292a1a251425164802130))).map Grid.toRows)
private def box17503_12_gram1937_run24 : Option (Grid 11) := box17503_12_gram1937_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1937_run24_eq : (box17503_12_gram1937_run16.bind (run row17503Orientation.signs 8 0x20a5a085a0925092504292a19081a251a941a241918021808240213032104296905292a1a251425164802130)) = box17503_12_gram1937_run24 := by decide +kernel

private def box17503_12_gram1937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1937_run24.bind (run row17503Orientation.signs 8 0x20a5a085a0925092504292a19081a251a941a2419180218082402130))).map Grid.toRows)
private def box17503_12_gram1937_run32 : Option (Grid 11) := box17503_12_gram1937_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1937_run32_eq : (box17503_12_gram1937_run24.bind (run row17503Orientation.signs 8 0x20a5a085a0925092504292a19081a251a941a2419180218082402130)) = box17503_12_gram1937_run32 := by decide +kernel

private def box17503_12_gram1937_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1937_run32.bind (run row17503Orientation.signs 6 0x20a5a085a0925092504292a1))).map Grid.toRows)
private def box17503_12_gram1937_run40 : Option (Grid 11) := box17503_12_gram1937_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1937_run40_eq : (box17503_12_gram1937_run32.bind (run row17503Orientation.signs 6 0x20a5a085a0925092504292a1)) = box17503_12_gram1937_run40 := by decide +kernel

private theorem box17503_12_gram1937_run : box17503_12_gram1936_left.bind (run row17503Orientation.signs 46 0x20a5a085a0925092504292a19081a251a941a241918021808240213032104296905292a1a251425164802130321082953295608454a3605292a143818671a251215053a850a865985198718384a18491a3819381a081908186718031) = box17503_12_gram1937_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x20a5a085a0925092504292a19081a251a941a241918021808240213032104296905292a1a251425164802130321082953295608454a3605292a143818671a251215053a850a865985198718384a18491a3819381a081908186718031 box17503_12_gram1937_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x20a5a085a0925092504292a19081a251a941a241918021808240213032104296905292a1a251425164802130321082953295608454a3605292a143818671a251215053a850a8659851987183 box17503_12_gram1937_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x20a5a085a0925092504292a19081a251a941a241918021808240213032104296905292a1a251425164802130321082953295608454a3605292a14381 box17503_12_gram1937_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x20a5a085a0925092504292a19081a251a941a241918021808240213032104296905292a1a251425164802130 box17503_12_gram1937_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x20a5a085a0925092504292a19081a251a941a2419180218082402130 box17503_12_gram1937_run32_eq (box17503_12_gram1937_run40_eq)))))

def box17503_12_gram1937 : Tree 11 := .close 46 0x20a5a085a0925092504292a19081a251a941a241918021808240213032104296905292a1a251425164802130321082953295608454a3605292a143818671a251215053a850a865985198718384a18491a3819381a081908186718031
private theorem box17503_12_gram1937_checked : box17503_12_gram1937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1936_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1937_run (by decide +kernel)

private def box17503_12_gram1938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1936_right.bind (run row17503Orientation.signs 8 0x905250429271726172512130321097a84296329591a4619454a392a3938190814351a2514251a9416480215095a875a853a891a861a851a850a886a7a69791a451a4608454a39783605287a184a150a18491a981a38193814381a081867184318031))).map Grid.toRows)
private def box17503_12_gram1938_run0 : Option (Grid 11) := box17503_12_gram1938_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1938_run0_eq : (box17503_12_gram1936_right.bind (run row17503Orientation.signs 8 0x905250429271726172512130321097a84296329591a4619454a392a3938190814351a2514251a9416480215095a875a853a891a861a851a850a886a7a69791a451a4608454a39783605287a184a150a18491a981a38193814381a081867184318031)) = box17503_12_gram1938_run0 := by decide +kernel

private def box17503_12_gram1938_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1938_run0.bind (run row17503Orientation.signs 8 0x905250429271726172512130321097a84296329591a4619454a392a3938190814351a2514251a9416480215095a875a853a891a861a851a850a886a7a69791a451a4608454a39783605287a184a150a18491))).map Grid.toRows)
private def box17503_12_gram1938_run8 : Option (Grid 11) := box17503_12_gram1938_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1938_run8_eq : (box17503_12_gram1938_run0.bind (run row17503Orientation.signs 8 0x905250429271726172512130321097a84296329591a4619454a392a3938190814351a2514251a9416480215095a875a853a891a861a851a850a886a7a69791a451a4608454a39783605287a184a150a18491)) = box17503_12_gram1938_run8 := by decide +kernel

private def box17503_12_gram1938_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1938_run8.bind (run row17503Orientation.signs 8 0x905250429271726172512130321097a84296329591a4619454a392a3938190814351a2514251a9416480215095a875a853a891a861a851a850a886a7a69791a451a4))).map Grid.toRows)
private def box17503_12_gram1938_run16 : Option (Grid 11) := box17503_12_gram1938_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1938_run16_eq : (box17503_12_gram1938_run8.bind (run row17503Orientation.signs 8 0x905250429271726172512130321097a84296329591a4619454a392a3938190814351a2514251a9416480215095a875a853a891a861a851a850a886a7a69791a451a4)) = box17503_12_gram1938_run16 := by decide +kernel

private def box17503_12_gram1938_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1938_run16.bind (run row17503Orientation.signs 8 0x905250429271726172512130321097a84296329591a4619454a392a3938190814351a2514251a9416480215095a875a853a8))).map Grid.toRows)
private def box17503_12_gram1938_run24 : Option (Grid 11) := box17503_12_gram1938_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1938_run24_eq : (box17503_12_gram1938_run16.bind (run row17503Orientation.signs 8 0x905250429271726172512130321097a84296329591a4619454a392a3938190814351a2514251a9416480215095a875a853a8)) = box17503_12_gram1938_run24 := by decide +kernel

private def box17503_12_gram1938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1938_run24.bind (run row17503Orientation.signs 8 0x905250429271726172512130321097a84296329591a4619454a392a3938190814351))).map Grid.toRows)
private def box17503_12_gram1938_run32 : Option (Grid 11) := box17503_12_gram1938_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1938_run32_eq : (box17503_12_gram1938_run24.bind (run row17503Orientation.signs 8 0x905250429271726172512130321097a84296329591a4619454a392a3938190814351)) = box17503_12_gram1938_run32 := by decide +kernel

private def box17503_12_gram1938_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1938_run32.bind (run row17503Orientation.signs 8 0x905250429271726172512130321097a84296))).map Grid.toRows)
private def box17503_12_gram1938_run40 : Option (Grid 11) := box17503_12_gram1938_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1938_run40_eq : (box17503_12_gram1938_run32.bind (run row17503Orientation.signs 8 0x905250429271726172512130321097a84296)) = box17503_12_gram1938_run40 := by decide +kernel

private def box17503_12_gram1938_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1938_run40.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_12_gram1938_run48 : Option (Grid 11) := box17503_12_gram1938_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1938_run48_eq : (box17503_12_gram1938_run40.bind (run row17503Orientation.signs 1 0x9052)) = box17503_12_gram1938_run48 := by decide +kernel

private theorem box17503_12_gram1938_run : box17503_12_gram1936_right.bind (run row17503Orientation.signs 49 0x905250429271726172512130321097a84296329591a4619454a392a3938190814351a2514251a9416480215095a875a853a891a861a851a850a886a7a69791a451a4608454a39783605287a184a150a18491a981a38193814381a081867184318031) = box17503_12_gram1938_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x905250429271726172512130321097a84296329591a4619454a392a3938190814351a2514251a9416480215095a875a853a891a861a851a850a886a7a69791a451a4608454a39783605287a184a150a18491a981a38193814381a081867184318031 box17503_12_gram1938_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x905250429271726172512130321097a84296329591a4619454a392a3938190814351a2514251a9416480215095a875a853a891a861a851a850a886a7a69791a451a4608454a39783605287a184a150a18491 box17503_12_gram1938_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x905250429271726172512130321097a84296329591a4619454a392a3938190814351a2514251a9416480215095a875a853a891a861a851a850a886a7a69791a451a4 box17503_12_gram1938_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x905250429271726172512130321097a84296329591a4619454a392a3938190814351a2514251a9416480215095a875a853a8 box17503_12_gram1938_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x905250429271726172512130321097a84296329591a4619454a392a3938190814351 box17503_12_gram1938_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x905250429271726172512130321097a84296 box17503_12_gram1938_run40_eq (box17503_12_gram1938_run48_eq))))))

def box17503_12_gram1938 : Tree 11 := .close 49 0x905250429271726172512130321097a84296329591a4619454a392a3938190814351a2514251a9416480215095a875a853a891a861a851a850a886a7a69791a451a4608454a39783605287a184a150a18491a981a38193814381a081867184318031
private theorem box17503_12_gram1938_checked : box17503_12_gram1938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1936_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1938_run (by decide +kernel)

def box17503_12_gram1936 : Tree 11 := .split 14 0x95a891a46194a941903164a991a4a94191a861a891a4718387a1a981 1 8 (163608991697155) box17503_12_gram1937 box17503_12_gram1938
private theorem box17503_12_gram1936_checked : box17503_12_gram1936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1935_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1936_run box17503_12_gram1936_left_eq box17503_12_gram1936_right_eq box17503_12_gram1937_checked box17503_12_gram1938_checked

private theorem box17503_12_gram1939_run : box17503_12_gram1935_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1935_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1935_right

private def box17503_12_gram1939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1935_right 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1939_left : Option (Grid 11) := box17503_12_gram1939_leftRows.map Grid.ofRows
private theorem box17503_12_gram1939_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1935_right 0 0 1 8 (163608991697155) false = box17503_12_gram1939_left := by decide +kernel

private def box17503_12_gram1939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1935_right 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1939_right : Option (Grid 11) := box17503_12_gram1939_rightRows.map Grid.ofRows
private theorem box17503_12_gram1939_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1935_right 0 0 1 8 (163608991697155) true = box17503_12_gram1939_right := by decide +kernel

private def box17503_12_gram1940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1939_left.bind (run row17503Orientation.signs 7 0x6052438150a884a140a1a0818031))).map Grid.toRows)
private def box17503_12_gram1940_run0 : Option (Grid 11) := box17503_12_gram1940_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1940_run0_eq : (box17503_12_gram1939_left.bind (run row17503Orientation.signs 7 0x6052438150a884a140a1a0818031)) = box17503_12_gram1940_run0 := by decide +kernel

private theorem box17503_12_gram1940_run : box17503_12_gram1939_left.bind (run row17503Orientation.signs 7 0x6052438150a884a140a1a0818031) = box17503_12_gram1940_run0 :=
  box17503_12_gram1940_run0_eq

private def box17503_12_gram1940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1940_run0 0 0 8 10 (-81748122988008) false).map Grid.toRows)
private def box17503_12_gram1940_left : Option (Grid 11) := box17503_12_gram1940_leftRows.map Grid.ofRows
private theorem box17503_12_gram1940_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1940_run0 0 0 8 10 (-81748122988008) false = box17503_12_gram1940_left := by decide +kernel

private def box17503_12_gram1940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1940_run0 0 0 8 10 (-81748122988008) true).map Grid.toRows)
private def box17503_12_gram1940_right : Option (Grid 11) := box17503_12_gram1940_rightRows.map Grid.ofRows
private theorem box17503_12_gram1940_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1940_run0 0 0 8 10 (-81748122988008) true = box17503_12_gram1940_right := by decide +kernel

private def box17503_12_gram1941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1940_left.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a9439243867142516480612095a893a8429691a4619454a3a94392a19381438140818671a2516480215091a451a46194605284a154a18491a941648053a891a851a890a850a886a791a47183a94387a184a1a381a081))).map Grid.toRows)
private def box17503_12_gram1941_run0 : Option (Grid 11) := box17503_12_gram1941_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1941_run0_eq : (box17503_12_gram1940_left.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a9439243867142516480612095a893a8429691a4619454a3a94392a19381438140818671a2516480215091a451a46194605284a154a18491a941648053a891a851a890a850a886a791a47183a94387a184a1a381a081)) = box17503_12_gram1941_run0 := by decide +kernel

private def box17503_12_gram1941_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1941_run0.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a9439243867142516480612095a893a8429691a4619454a3a94392a19381438140818671a2516480215091a451a46194605284a154a18491a941648053a891a851a890a850a8))).map Grid.toRows)
private def box17503_12_gram1941_run8 : Option (Grid 11) := box17503_12_gram1941_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1941_run8_eq : (box17503_12_gram1941_run0.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a9439243867142516480612095a893a8429691a4619454a3a94392a19381438140818671a2516480215091a451a46194605284a154a18491a941648053a891a851a890a850a8)) = box17503_12_gram1941_run8 := by decide +kernel

private def box17503_12_gram1941_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1941_run8.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a9439243867142516480612095a893a8429691a4619454a3a94392a19381438140818671a2516480215091a451a46194605284a154a1))).map Grid.toRows)
private def box17503_12_gram1941_run16 : Option (Grid 11) := box17503_12_gram1941_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1941_run16_eq : (box17503_12_gram1941_run8.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a9439243867142516480612095a893a8429691a4619454a3a94392a19381438140818671a2516480215091a451a46194605284a154a1)) = box17503_12_gram1941_run16 := by decide +kernel

private def box17503_12_gram1941_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1941_run16.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a9439243867142516480612095a893a8429691a4619454a3a94392a19381438140818671a251))).map Grid.toRows)
private def box17503_12_gram1941_run24 : Option (Grid 11) := box17503_12_gram1941_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1941_run24_eq : (box17503_12_gram1941_run16.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a9439243867142516480612095a893a8429691a4619454a3a94392a19381438140818671a251)) = box17503_12_gram1941_run24 := by decide +kernel

private def box17503_12_gram1941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1941_run24.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a9439243867142516480612095a893a8429691a46194))).map Grid.toRows)
private def box17503_12_gram1941_run32 : Option (Grid 11) := box17503_12_gram1941_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1941_run32_eq : (box17503_12_gram1941_run24.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a9439243867142516480612095a893a8429691a46194)) = box17503_12_gram1941_run32 := by decide +kernel

private def box17503_12_gram1941_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1941_run32.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a94392438671))).map Grid.toRows)
private def box17503_12_gram1941_run40 : Option (Grid 11) := box17503_12_gram1941_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1941_run40_eq : (box17503_12_gram1941_run32.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a94392438671)) = box17503_12_gram1941_run40 := by decide +kernel

private def box17503_12_gram1941_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1941_run40.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a8))).map Grid.toRows)
private def box17503_12_gram1941_run48 : Option (Grid 11) := box17503_12_gram1941_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1941_run48_eq : (box17503_12_gram1941_run40.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a8)) = box17503_12_gram1941_run48 := by decide +kernel

private def box17503_12_gram1941_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1941_run48.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a28590626052))).map Grid.toRows)
private def box17503_12_gram1941_run56 : Option (Grid 11) := box17503_12_gram1941_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1941_run56_eq : (box17503_12_gram1941_run48.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a28590626052)) = box17503_12_gram1941_run56 := by decide +kernel

private def box17503_12_gram1941_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1941_run56.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a241918021303210))).map Grid.toRows)
private def box17503_12_gram1941_run64 : Option (Grid 11) := box17503_12_gram1941_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1941_run64_eq : (box17503_12_gram1941_run56.bind (run row17503Orientation.signs 8 0x9052504292a1a2919081a251a941a241918021303210)) = box17503_12_gram1941_run64 := by decide +kernel

private def box17503_12_gram1941_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1941_run64.bind (run row17503Orientation.signs 3 0x9052504292a1))).map Grid.toRows)
private def box17503_12_gram1941_run72 : Option (Grid 11) := box17503_12_gram1941_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1941_run72_eq : (box17503_12_gram1941_run64.bind (run row17503Orientation.signs 3 0x9052504292a1)) = box17503_12_gram1941_run72 := by decide +kernel

private theorem box17503_12_gram1941_run : box17503_12_gram1940_left.bind (run row17503Orientation.signs 75 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a9439243867142516480612095a893a8429691a4619454a3a94392a19381438140818671a2516480215091a451a46194605284a154a18491a941648053a891a851a890a850a886a791a47183a94387a184a1a381a081) = box17503_12_gram1941_run72 :=
  run_from_eq row17503Orientation.signs 8 67 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a9439243867142516480612095a893a8429691a4619454a3a94392a19381438140818671a2516480215091a451a46194605284a154a18491a941648053a891a851a890a850a886a791a47183a94387a184a1a381a081 box17503_12_gram1941_run0_eq (run_from_eq row17503Orientation.signs 8 59 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a9439243867142516480612095a893a8429691a4619454a3a94392a19381438140818671a2516480215091a451a46194605284a154a18491a941648053a891a851a890a850a8 box17503_12_gram1941_run8_eq (run_from_eq row17503Orientation.signs 8 51 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a9439243867142516480612095a893a8429691a4619454a3a94392a19381438140818671a2516480215091a451a46194605284a154a1 box17503_12_gram1941_run16_eq (run_from_eq row17503Orientation.signs 8 43 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a9439243867142516480612095a893a8429691a4619454a3a94392a19381438140818671a251 box17503_12_gram1941_run24_eq (run_from_eq row17503Orientation.signs 8 35 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a9439243867142516480612095a893a8429691a46194 box17503_12_gram1941_run32_eq (run_from_eq row17503Orientation.signs 8 27 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a94392438671 box17503_12_gram1941_run40_eq (run_from_eq row17503Orientation.signs 8 19 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a8 box17503_12_gram1941_run48_eq (run_from_eq row17503Orientation.signs 8 11 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a28590626052 box17503_12_gram1941_run56_eq (run_from_eq row17503Orientation.signs 8 3 0x9052504292a1a2919081a251a941a241918021303210 box17503_12_gram1941_run64_eq (box17503_12_gram1941_run72_eq)))))))))

def box17503_12_gram1941 : Tree 11 := .close 75 0x9052504292a1a2919081a251a941a24191802130321032a85098429682a58295a2859062605292a19081a25164802180213095a832a86598519882a582956084a9439243867142516480612095a893a8429691a4619454a3a94392a19381438140818671a2516480215091a451a46194605284a154a18491a941648053a891a851a890a850a886a791a47183a94387a184a1a381a081
private theorem box17503_12_gram1941_checked : box17503_12_gram1941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1940_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1941_run (by decide +kernel)

private def box17503_12_gram1942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1940_right.bind (run row17503Orientation.signs 8 0x50a2509292a1a2919081a251a24191802130321032a8429682a5829591a4905292a19081a2512180213095a88295329592a3a9436480321095a893a882a5a943605293814381a251215053a891a851a890a850a886a784a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1942_run0 : Option (Grid 11) := box17503_12_gram1942_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1942_run0_eq : (box17503_12_gram1940_right.bind (run row17503Orientation.signs 8 0x50a2509292a1a2919081a251a24191802130321032a8429682a5829591a4905292a19081a2512180213095a88295329592a3a9436480321095a893a882a5a943605293814381a251215053a891a851a890a850a886a784a140a1a381a081)) = box17503_12_gram1942_run0 := by decide +kernel

private def box17503_12_gram1942_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1942_run0.bind (run row17503Orientation.signs 8 0x50a2509292a1a2919081a251a24191802130321032a8429682a5829591a4905292a19081a2512180213095a88295329592a3a9436480321095a893a882a5a943605293814381a251215053a891a8))).map Grid.toRows)
private def box17503_12_gram1942_run8 : Option (Grid 11) := box17503_12_gram1942_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1942_run8_eq : (box17503_12_gram1942_run0.bind (run row17503Orientation.signs 8 0x50a2509292a1a2919081a251a24191802130321032a8429682a5829591a4905292a19081a2512180213095a88295329592a3a9436480321095a893a882a5a943605293814381a251215053a891a8)) = box17503_12_gram1942_run8 := by decide +kernel

private def box17503_12_gram1942_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1942_run8.bind (run row17503Orientation.signs 8 0x50a2509292a1a2919081a251a24191802130321032a8429682a5829591a4905292a19081a2512180213095a88295329592a3a9436480321095a893a882a5))).map Grid.toRows)
private def box17503_12_gram1942_run16 : Option (Grid 11) := box17503_12_gram1942_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1942_run16_eq : (box17503_12_gram1942_run8.bind (run row17503Orientation.signs 8 0x50a2509292a1a2919081a251a24191802130321032a8429682a5829591a4905292a19081a2512180213095a88295329592a3a9436480321095a893a882a5)) = box17503_12_gram1942_run16 := by decide +kernel

private def box17503_12_gram1942_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1942_run16.bind (run row17503Orientation.signs 8 0x50a2509292a1a2919081a251a24191802130321032a8429682a5829591a4905292a19081a2512180213095a88295))).map Grid.toRows)
private def box17503_12_gram1942_run24 : Option (Grid 11) := box17503_12_gram1942_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1942_run24_eq : (box17503_12_gram1942_run16.bind (run row17503Orientation.signs 8 0x50a2509292a1a2919081a251a24191802130321032a8429682a5829591a4905292a19081a2512180213095a88295)) = box17503_12_gram1942_run24 := by decide +kernel

private def box17503_12_gram1942_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1942_run24.bind (run row17503Orientation.signs 8 0x50a2509292a1a2919081a251a24191802130321032a8429682a5829591a4))).map Grid.toRows)
private def box17503_12_gram1942_run32 : Option (Grid 11) := box17503_12_gram1942_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1942_run32_eq : (box17503_12_gram1942_run24.bind (run row17503Orientation.signs 8 0x50a2509292a1a2919081a251a24191802130321032a8429682a5829591a4)) = box17503_12_gram1942_run32 := by decide +kernel

private def box17503_12_gram1942_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1942_run32.bind (run row17503Orientation.signs 7 0x50a2509292a1a2919081a251a241))).map Grid.toRows)
private def box17503_12_gram1942_run40 : Option (Grid 11) := box17503_12_gram1942_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1942_run40_eq : (box17503_12_gram1942_run32.bind (run row17503Orientation.signs 7 0x50a2509292a1a2919081a251a241)) = box17503_12_gram1942_run40 := by decide +kernel

private theorem box17503_12_gram1942_run : box17503_12_gram1940_right.bind (run row17503Orientation.signs 47 0x50a2509292a1a2919081a251a24191802130321032a8429682a5829591a4905292a19081a2512180213095a88295329592a3a9436480321095a893a882a5a943605293814381a251215053a891a851a890a850a886a784a140a1a381a081) = box17503_12_gram1942_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x50a2509292a1a2919081a251a24191802130321032a8429682a5829591a4905292a19081a2512180213095a88295329592a3a9436480321095a893a882a5a943605293814381a251215053a891a851a890a850a886a784a140a1a381a081 box17503_12_gram1942_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x50a2509292a1a2919081a251a24191802130321032a8429682a5829591a4905292a19081a2512180213095a88295329592a3a9436480321095a893a882a5a943605293814381a251215053a891a8 box17503_12_gram1942_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x50a2509292a1a2919081a251a24191802130321032a8429682a5829591a4905292a19081a2512180213095a88295329592a3a9436480321095a893a882a5 box17503_12_gram1942_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x50a2509292a1a2919081a251a24191802130321032a8429682a5829591a4905292a19081a2512180213095a88295 box17503_12_gram1942_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x50a2509292a1a2919081a251a24191802130321032a8429682a5829591a4 box17503_12_gram1942_run32_eq (box17503_12_gram1942_run40_eq)))))

def box17503_12_gram1942 : Tree 11 := .close 47 0x50a2509292a1a2919081a251a24191802130321032a8429682a5829591a4905292a19081a2512180213095a88295329592a3a9436480321095a893a882a5a943605293814381a251215053a891a851a890a850a886a784a140a1a381a081
private theorem box17503_12_gram1942_checked : box17503_12_gram1942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1940_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1942_run (by decide +kernel)

def box17503_12_gram1940 : Tree 11 := .split 7 0x6052438150a884a140a1a0818031 8 10 (-81748122988008) box17503_12_gram1941 box17503_12_gram1942
private theorem box17503_12_gram1940_checked : box17503_12_gram1940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1939_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1940_run box17503_12_gram1940_left_eq box17503_12_gram1940_right_eq box17503_12_gram1941_checked box17503_12_gram1942_checked

private def box17503_12_gram1943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1939_right.bind (run row17503Orientation.signs 8 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a86598519850989052605292a190818671a251213095a832a865988295619492a39381a251a94164802150321095a891a451a4605254a1a941215091a851a890a850a886a791a47183a94387a184a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_12_gram1943_run0 : Option (Grid 11) := box17503_12_gram1943_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1943_run0_eq : (box17503_12_gram1939_right.bind (run row17503Orientation.signs 8 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a86598519850989052605292a190818671a251213095a832a865988295619492a39381a251a94164802150321095a891a451a4605254a1a941215091a851a890a850a886a791a47183a94387a184a1a38193814381a08184318031)) = box17503_12_gram1943_run0 := by decide +kernel

private def box17503_12_gram1943_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1943_run0.bind (run row17503Orientation.signs 8 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a86598519850989052605292a190818671a251213095a832a865988295619492a39381a251a94164802150321095a891a451a4605254a1a941215091a851a890a850a886a791a47183a943))).map Grid.toRows)
private def box17503_12_gram1943_run8 : Option (Grid 11) := box17503_12_gram1943_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1943_run8_eq : (box17503_12_gram1943_run0.bind (run row17503Orientation.signs 8 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a86598519850989052605292a190818671a251213095a832a865988295619492a39381a251a94164802150321095a891a451a4605254a1a941215091a851a890a850a886a791a47183a943)) = box17503_12_gram1943_run8 := by decide +kernel

private def box17503_12_gram1943_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1943_run8.bind (run row17503Orientation.signs 8 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a86598519850989052605292a190818671a251213095a832a865988295619492a39381a251a94164802150321095a891a451a4605254a1a9412150))).map Grid.toRows)
private def box17503_12_gram1943_run16 : Option (Grid 11) := box17503_12_gram1943_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1943_run16_eq : (box17503_12_gram1943_run8.bind (run row17503Orientation.signs 8 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a86598519850989052605292a190818671a251213095a832a865988295619492a39381a251a94164802150321095a891a451a4605254a1a9412150)) = box17503_12_gram1943_run16 := by decide +kernel

private def box17503_12_gram1943_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1943_run16.bind (run row17503Orientation.signs 8 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a86598519850989052605292a190818671a251213095a832a865988295619492a39381a251a94164802150))).map Grid.toRows)
private def box17503_12_gram1943_run24 : Option (Grid 11) := box17503_12_gram1943_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1943_run24_eq : (box17503_12_gram1943_run16.bind (run row17503Orientation.signs 8 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a86598519850989052605292a190818671a251213095a832a865988295619492a39381a251a94164802150)) = box17503_12_gram1943_run24 := by decide +kernel

private def box17503_12_gram1943_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1943_run24.bind (run row17503Orientation.signs 8 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a86598519850989052605292a190818671a251213095a832a86598))).map Grid.toRows)
private def box17503_12_gram1943_run32 : Option (Grid 11) := box17503_12_gram1943_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1943_run32_eq : (box17503_12_gram1943_run24.bind (run row17503Orientation.signs 8 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a86598519850989052605292a190818671a251213095a832a86598)) = box17503_12_gram1943_run32 := by decide +kernel

private def box17503_12_gram1943_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1943_run32.bind (run row17503Orientation.signs 8 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a865985198509890526052))).map Grid.toRows)
private def box17503_12_gram1943_run40 : Option (Grid 11) := box17503_12_gram1943_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1943_run40_eq : (box17503_12_gram1943_run32.bind (run row17503Orientation.signs 8 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a865985198509890526052)) = box17503_12_gram1943_run40 := by decide +kernel

private def box17503_12_gram1943_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1943_run40.bind (run row17503Orientation.signs 8 0x2096609460844093609260829052605292a193819081a2717261a25150218690648091802130))).map Grid.toRows)
private def box17503_12_gram1943_run48 : Option (Grid 11) := box17503_12_gram1943_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1943_run48_eq : (box17503_12_gram1943_run40.bind (run row17503Orientation.signs 8 0x2096609460844093609260829052605292a193819081a2717261a25150218690648091802130)) = box17503_12_gram1943_run48 := by decide +kernel

private def box17503_12_gram1943_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1943_run48.bind (run row17503Orientation.signs 8 0x2096609460844093609260829052605292a193819081))).map Grid.toRows)
private def box17503_12_gram1943_run56 : Option (Grid 11) := box17503_12_gram1943_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1943_run56_eq : (box17503_12_gram1943_run48.bind (run row17503Orientation.signs 8 0x2096609460844093609260829052605292a193819081)) = box17503_12_gram1943_run56 := by decide +kernel

private def box17503_12_gram1943_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1943_run56.bind (run row17503Orientation.signs 3 0x209660946084))).map Grid.toRows)
private def box17503_12_gram1943_run64 : Option (Grid 11) := box17503_12_gram1943_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1943_run64_eq : (box17503_12_gram1943_run56.bind (run row17503Orientation.signs 3 0x209660946084)) = box17503_12_gram1943_run64 := by decide +kernel

private theorem box17503_12_gram1943_run : box17503_12_gram1939_right.bind (run row17503Orientation.signs 67 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a86598519850989052605292a190818671a251213095a832a865988295619492a39381a251a94164802150321095a891a451a4605254a1a941215091a851a890a850a886a791a47183a94387a184a1a38193814381a08184318031) = box17503_12_gram1943_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a86598519850989052605292a190818671a251213095a832a865988295619492a39381a251a94164802150321095a891a451a4605254a1a941215091a851a890a850a886a791a47183a94387a184a1a38193814381a08184318031 box17503_12_gram1943_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a86598519850989052605292a190818671a251213095a832a865988295619492a39381a251a94164802150321095a891a451a4605254a1a941215091a851a890a850a886a791a47183a943 box17503_12_gram1943_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a86598519850989052605292a190818671a251213095a832a865988295619492a39381a251a94164802150321095a891a451a4605254a1a9412150 box17503_12_gram1943_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a86598519850989052605292a190818671a251213095a832a865988295619492a39381a251a94164802150 box17503_12_gram1943_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a86598519850989052605292a190818671a251213095a832a86598 box17503_12_gram1943_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a865985198509890526052 box17503_12_gram1943_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x2096609460844093609260829052605292a193819081a2717261a25150218690648091802130 box17503_12_gram1943_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x2096609460844093609260829052605292a193819081 box17503_12_gram1943_run56_eq (box17503_12_gram1943_run64_eq))))))))

def box17503_12_gram1943 : Tree 11 := .close 67 0x2096609460844093609260829052605292a193819081a2717261a251502186906480918021306120321032a86598519850989052605292a190818671a251213095a832a865988295619492a39381a251a94164802150321095a891a451a4605254a1a941215091a851a890a850a886a791a47183a94387a184a1a38193814381a08184318031
private theorem box17503_12_gram1943_checked : box17503_12_gram1943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1939_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1943_run (by decide +kernel)

def box17503_12_gram1939 : Tree 11 := .split 0 0x0 1 8 (163608991697155) box17503_12_gram1940 box17503_12_gram1943
private theorem box17503_12_gram1939_checked : box17503_12_gram1939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1935_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1939_run box17503_12_gram1939_left_eq box17503_12_gram1939_right_eq box17503_12_gram1940_checked box17503_12_gram1943_checked

def box17503_12_gram1935 : Tree 11 := .split 11 0x9543438184919381503153a884a154a140a1a371a031 8 10 (-87961694398549) box17503_12_gram1936 box17503_12_gram1939
private theorem box17503_12_gram1935_checked : box17503_12_gram1935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1934_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1935_run box17503_12_gram1935_left_eq box17503_12_gram1935_right_eq box17503_12_gram1936_checked box17503_12_gram1939_checked

private def box17503_12_gram1944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1934_right.bind (run row17503Orientation.signs 8 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a18671648061948671a941648086a7a69791a451a46194608454a18491a9416480519886a7a69791a451a495a3605254a1849197819381a941a31053a891a861a850a891a4718387a184a150a140a1a081a371a941a031))).map Grid.toRows)
private def box17503_12_gram1944_run0 : Option (Grid 11) := box17503_12_gram1944_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1944_run0_eq : (box17503_12_gram1934_right.bind (run row17503Orientation.signs 8 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a18671648061948671a941648086a7a69791a451a46194608454a18491a9416480519886a7a69791a451a495a3605254a1849197819381a941a31053a891a861a850a891a4718387a184a150a140a1a081a371a941a031)) = box17503_12_gram1944_run0 := by decide +kernel

private def box17503_12_gram1944_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1944_run0.bind (run row17503Orientation.signs 8 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a18671648061948671a941648086a7a69791a451a46194608454a18491a9416480519886a7a69791a451a495a3605254a1849197819381a941a31053a891a861a850a891a47183))).map Grid.toRows)
private def box17503_12_gram1944_run8 : Option (Grid 11) := box17503_12_gram1944_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1944_run8_eq : (box17503_12_gram1944_run0.bind (run row17503Orientation.signs 8 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a18671648061948671a941648086a7a69791a451a46194608454a18491a9416480519886a7a69791a451a495a3605254a1849197819381a941a31053a891a861a850a891a47183)) = box17503_12_gram1944_run8 := by decide +kernel

private def box17503_12_gram1944_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1944_run8.bind (run row17503Orientation.signs 8 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a18671648061948671a941648086a7a69791a451a46194608454a18491a9416480519886a7a69791a451a495a3605254a1849197819381))).map Grid.toRows)
private def box17503_12_gram1944_run16 : Option (Grid 11) := box17503_12_gram1944_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1944_run16_eq : (box17503_12_gram1944_run8.bind (run row17503Orientation.signs 8 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a18671648061948671a941648086a7a69791a451a46194608454a18491a9416480519886a7a69791a451a495a3605254a1849197819381)) = box17503_12_gram1944_run16 := by decide +kernel

private def box17503_12_gram1944_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1944_run16.bind (run row17503Orientation.signs 8 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a18671648061948671a941648086a7a69791a451a46194608454a18491a9416480519886a7a697))).map Grid.toRows)
private def box17503_12_gram1944_run24 : Option (Grid 11) := box17503_12_gram1944_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1944_run24_eq : (box17503_12_gram1944_run16.bind (run row17503Orientation.signs 8 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a18671648061948671a941648086a7a69791a451a46194608454a18491a9416480519886a7a697)) = box17503_12_gram1944_run24 := by decide +kernel

private def box17503_12_gram1944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1944_run24.bind (run row17503Orientation.signs 8 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a18671648061948671a941648086a7a69791a451a46194))).map Grid.toRows)
private def box17503_12_gram1944_run32 : Option (Grid 11) := box17503_12_gram1944_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1944_run32_eq : (box17503_12_gram1944_run24.bind (run row17503Orientation.signs 8 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a18671648061948671a941648086a7a69791a451a46194)) = box17503_12_gram1944_run32 := by decide +kernel

private def box17503_12_gram1944_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1944_run32.bind (run row17503Orientation.signs 8 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a1867164806194))).map Grid.toRows)
private def box17503_12_gram1944_run40 : Option (Grid 11) := box17503_12_gram1944_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1944_run40_eq : (box17503_12_gram1944_run32.bind (run row17503Orientation.signs 8 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a1867164806194)) = box17503_12_gram1944_run40 := by decide +kernel

private def box17503_12_gram1944_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1944_run40.bind (run row17503Orientation.signs 8 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a9416480))).map Grid.toRows)
private def box17503_12_gram1944_run48 : Option (Grid 11) := box17503_12_gram1944_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1944_run48_eq : (box17503_12_gram1944_run40.bind (run row17503Orientation.signs 8 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a9416480)) = box17503_12_gram1944_run48 := by decide +kernel

private def box17503_12_gram1944_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1944_run48.bind (run row17503Orientation.signs 8 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941))).map Grid.toRows)
private def box17503_12_gram1944_run56 : Option (Grid 11) := box17503_12_gram1944_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1944_run56_eq : (box17503_12_gram1944_run48.bind (run row17503Orientation.signs 8 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941)) = box17503_12_gram1944_run56 := by decide +kernel

private def box17503_12_gram1944_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1944_run56.bind (run row17503Orientation.signs 8 0x61946084867164806194867164806194608486716480619486716480))).map Grid.toRows)
private def box17503_12_gram1944_run64 : Option (Grid 11) := box17503_12_gram1944_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1944_run64_eq : (box17503_12_gram1944_run56.bind (run row17503Orientation.signs 8 0x61946084867164806194867164806194608486716480619486716480)) = box17503_12_gram1944_run64 := by decide +kernel

private def box17503_12_gram1944_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1944_run64.bind (run row17503Orientation.signs 6 0x619460848671648061948671))).map Grid.toRows)
private def box17503_12_gram1944_run72 : Option (Grid 11) := box17503_12_gram1944_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1944_run72_eq : (box17503_12_gram1944_run64.bind (run row17503Orientation.signs 6 0x619460848671648061948671)) = box17503_12_gram1944_run72 := by decide +kernel

private theorem box17503_12_gram1944_run : box17503_12_gram1934_right.bind (run row17503Orientation.signs 78 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a18671648061948671a941648086a7a69791a451a46194608454a18491a9416480519886a7a69791a451a495a3605254a1849197819381a941a31053a891a861a850a891a4718387a184a150a140a1a081a371a941a031) = box17503_12_gram1944_run72 :=
  run_from_eq row17503Orientation.signs 8 70 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a18671648061948671a941648086a7a69791a451a46194608454a18491a9416480519886a7a69791a451a495a3605254a1849197819381a941a31053a891a861a850a891a4718387a184a150a140a1a081a371a941a031 box17503_12_gram1944_run0_eq (run_from_eq row17503Orientation.signs 8 62 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a18671648061948671a941648086a7a69791a451a46194608454a18491a9416480519886a7a69791a451a495a3605254a1849197819381a941a31053a891a861a850a891a47183 box17503_12_gram1944_run8_eq (run_from_eq row17503Orientation.signs 8 54 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a18671648061948671a941648086a7a69791a451a46194608454a18491a9416480519886a7a69791a451a495a3605254a1849197819381 box17503_12_gram1944_run16_eq (run_from_eq row17503Orientation.signs 8 46 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a18671648061948671a941648086a7a69791a451a46194608454a18491a9416480519886a7a697 box17503_12_gram1944_run24_eq (run_from_eq row17503Orientation.signs 8 38 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a18671648061948671a941648086a7a69791a451a46194 box17503_12_gram1944_run32_eq (run_from_eq row17503Orientation.signs 8 30 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a1867164806194 box17503_12_gram1944_run40_eq (run_from_eq row17503Orientation.signs 8 22 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a9416480 box17503_12_gram1944_run48_eq (run_from_eq row17503Orientation.signs 8 14 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941 box17503_12_gram1944_run56_eq (run_from_eq row17503Orientation.signs 8 6 0x61946084867164806194867164806194608486716480619486716480 box17503_12_gram1944_run64_eq (box17503_12_gram1944_run72_eq)))))))))

private def box17503_12_gram1944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1944_run72 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1944_left : Option (Grid 11) := box17503_12_gram1944_leftRows.map Grid.ofRows
private theorem box17503_12_gram1944_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1944_run72 0 0 8 10 (-87961694398549) false = box17503_12_gram1944_left := by decide +kernel

private def box17503_12_gram1944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1944_run72 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1944_right : Option (Grid 11) := box17503_12_gram1944_rightRows.map Grid.ofRows
private theorem box17503_12_gram1944_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1944_run72 0 0 8 10 (-87961694398549) true = box17503_12_gram1944_right := by decide +kernel

private def box17503_12_gram1945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1944_left.bind (run row17503Orientation.signs 8 0x931093a891a490626052927172617251a9419031215075a891a861a851a850a8608487a184a1a081))).map Grid.toRows)
private def box17503_12_gram1945_run0 : Option (Grid 11) := box17503_12_gram1945_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1945_run0_eq : (box17503_12_gram1944_left.bind (run row17503Orientation.signs 8 0x931093a891a490626052927172617251a9419031215075a891a861a851a850a8608487a184a1a081)) = box17503_12_gram1945_run0 := by decide +kernel

private def box17503_12_gram1945_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1945_run0.bind (run row17503Orientation.signs 8 0x931093a891a490626052927172617251a9419031215075a8))).map Grid.toRows)
private def box17503_12_gram1945_run8 : Option (Grid 11) := box17503_12_gram1945_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1945_run8_eq : (box17503_12_gram1945_run0.bind (run row17503Orientation.signs 8 0x931093a891a490626052927172617251a9419031215075a8)) = box17503_12_gram1945_run8 := by decide +kernel

private def box17503_12_gram1945_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1945_run8.bind (run row17503Orientation.signs 4 0x931093a891a49062))).map Grid.toRows)
private def box17503_12_gram1945_run16 : Option (Grid 11) := box17503_12_gram1945_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1945_run16_eq : (box17503_12_gram1945_run8.bind (run row17503Orientation.signs 4 0x931093a891a49062)) = box17503_12_gram1945_run16 := by decide +kernel

private theorem box17503_12_gram1945_run : box17503_12_gram1944_left.bind (run row17503Orientation.signs 20 0x931093a891a490626052927172617251a9419031215075a891a861a851a850a8608487a184a1a081) = box17503_12_gram1945_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x931093a891a490626052927172617251a9419031215075a891a861a851a850a8608487a184a1a081 box17503_12_gram1945_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x931093a891a490626052927172617251a9419031215075a8 box17503_12_gram1945_run8_eq (box17503_12_gram1945_run16_eq))

def box17503_12_gram1945 : Tree 11 := .close 20 0x931093a891a490626052927172617251a9419031215075a891a861a851a850a8608487a184a1a081
private theorem box17503_12_gram1945_checked : box17503_12_gram1945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1944_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1945_run (by decide +kernel)

private def box17503_12_gram1946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1944_right.bind (run row17503Orientation.signs 8 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a4619492439062605254a192a184914351a2514251a941903164802130321095a893a865984296329591a451a46084605254a18491867192717251a9416480215097a895a875a893a853a891a861a851a850a8619486716480))).map Grid.toRows)
private def box17503_12_gram1946_run0 : Option (Grid 11) := box17503_12_gram1946_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1946_run0_eq : (box17503_12_gram1944_right.bind (run row17503Orientation.signs 8 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a4619492439062605254a192a184914351a2514251a941903164802130321095a893a865984296329591a451a46084605254a18491867192717251a9416480215097a895a875a893a853a891a861a851a850a8619486716480)) = box17503_12_gram1946_run0 := by decide +kernel

private def box17503_12_gram1946_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1946_run0.bind (run row17503Orientation.signs 8 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a4619492439062605254a192a184914351a2514251a941903164802130321095a893a865984296329591a451a46084605254a18491867192717251a9416480215097a895a875a893a8))).map Grid.toRows)
private def box17503_12_gram1946_run8 : Option (Grid 11) := box17503_12_gram1946_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1946_run8_eq : (box17503_12_gram1946_run0.bind (run row17503Orientation.signs 8 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a4619492439062605254a192a184914351a2514251a941903164802130321095a893a865984296329591a451a46084605254a18491867192717251a9416480215097a895a875a893a8)) = box17503_12_gram1946_run8 := by decide +kernel

private def box17503_12_gram1946_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1946_run8.bind (run row17503Orientation.signs 8 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a4619492439062605254a192a184914351a2514251a941903164802130321095a893a865984296329591a451a46084605254a1849186719271))).map Grid.toRows)
private def box17503_12_gram1946_run16 : Option (Grid 11) := box17503_12_gram1946_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1946_run16_eq : (box17503_12_gram1946_run8.bind (run row17503Orientation.signs 8 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a4619492439062605254a192a184914351a2514251a941903164802130321095a893a865984296329591a451a46084605254a1849186719271)) = box17503_12_gram1946_run16 := by decide +kernel

private def box17503_12_gram1946_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1946_run16.bind (run row17503Orientation.signs 8 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a4619492439062605254a192a184914351a2514251a941903164802130321095a893a8659842963295))).map Grid.toRows)
private def box17503_12_gram1946_run24 : Option (Grid 11) := box17503_12_gram1946_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1946_run24_eq : (box17503_12_gram1946_run16.bind (run row17503Orientation.signs 8 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a4619492439062605254a192a184914351a2514251a941903164802130321095a893a8659842963295)) = box17503_12_gram1946_run24 := by decide +kernel

private def box17503_12_gram1946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1946_run24.bind (run row17503Orientation.signs 8 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a4619492439062605254a192a184914351a2514251a9419031))).map Grid.toRows)
private def box17503_12_gram1946_run32 : Option (Grid 11) := box17503_12_gram1946_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1946_run32_eq : (box17503_12_gram1946_run24.bind (run row17503Orientation.signs 8 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a4619492439062605254a192a184914351a2514251a9419031)) = box17503_12_gram1946_run32 := by decide +kernel

private def box17503_12_gram1946_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1946_run32.bind (run row17503Orientation.signs 8 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a46194924390626052))).map Grid.toRows)
private def box17503_12_gram1946_run40 : Option (Grid 11) := box17503_12_gram1946_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1946_run40_eq : (box17503_12_gram1946_run32.bind (run row17503Orientation.signs 8 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a46194924390626052)) = box17503_12_gram1946_run40 := by decide +kernel

private def box17503_12_gram1946_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1946_run40.bind (run row17503Orientation.signs 8 0x9052504254a192717261903191802180824021306120321097a893a832a85098))).map Grid.toRows)
private def box17503_12_gram1946_run48 : Option (Grid 11) := box17503_12_gram1946_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1946_run48_eq : (box17503_12_gram1946_run40.bind (run row17503Orientation.signs 8 0x9052504254a192717261903191802180824021306120321097a893a832a85098)) = box17503_12_gram1946_run48 := by decide +kernel

private def box17503_12_gram1946_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1946_run48.bind (run row17503Orientation.signs 8 0x9052504254a192717261903191802180))).map Grid.toRows)
private def box17503_12_gram1946_run56 : Option (Grid 11) := box17503_12_gram1946_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1946_run56_eq : (box17503_12_gram1946_run48.bind (run row17503Orientation.signs 8 0x9052504254a192717261903191802180)) = box17503_12_gram1946_run56 := by decide +kernel

private theorem box17503_12_gram1946_run : box17503_12_gram1944_right.bind (run row17503Orientation.signs 64 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a4619492439062605254a192a184914351a2514251a941903164802130321095a893a865984296329591a451a46084605254a18491867192717251a9416480215097a895a875a893a853a891a861a851a850a8619486716480) = box17503_12_gram1946_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a4619492439062605254a192a184914351a2514251a941903164802130321095a893a865984296329591a451a46084605254a18491867192717251a9416480215097a895a875a893a853a891a861a851a850a8619486716480 box17503_12_gram1946_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a4619492439062605254a192a184914351a2514251a941903164802130321095a893a865984296329591a451a46084605254a18491867192717251a9416480215097a895a875a893a8 box17503_12_gram1946_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a4619492439062605254a192a184914351a2514251a941903164802130321095a893a865984296329591a451a46084605254a1849186719271 box17503_12_gram1946_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a4619492439062605254a192a184914351a2514251a941903164802130321095a893a8659842963295 box17503_12_gram1946_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a4619492439062605254a192a184914351a2514251a9419031 box17503_12_gram1946_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a46194924390626052 box17503_12_gram1946_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x9052504254a192717261903191802180824021306120321097a893a832a85098 box17503_12_gram1946_run48_eq (box17503_12_gram1946_run56_eq)))))))

def box17503_12_gram1946 : Tree 11 := .close 64 0x9052504254a192717261903191802180824021306120321097a893a832a850984296829591a451a4619492439062605254a192a184914351a2514251a941903164802130321095a893a865984296329591a451a46084605254a18491867192717251a9416480215097a895a875a893a853a891a861a851a850a8619486716480
private theorem box17503_12_gram1946_checked : box17503_12_gram1946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1944_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1946_run (by decide +kernel)

def box17503_12_gram1944 : Tree 11 := .split 78 0x6194608486716480619486716480619460848671648061948671648091a451a46194608454a184918671a941648091a451a4619454a18671a941648091a451a46194608454a18671648061948671a941648086a7a69791a451a46194608454a18491a9416480519886a7a69791a451a495a3605254a1849197819381a941a31053a891a861a850a891a4718387a184a150a140a1a081a371a941a031 8 10 (-87961694398549) box17503_12_gram1945 box17503_12_gram1946
private theorem box17503_12_gram1944_checked : box17503_12_gram1944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1934_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1944_run box17503_12_gram1944_left_eq box17503_12_gram1944_right_eq box17503_12_gram1945_checked box17503_12_gram1946_checked

def box17503_12_gram1934 : Tree 11 := .split 5 0x51a451987183a0818031 1 10 (162524551325042) box17503_12_gram1935 box17503_12_gram1944
private theorem box17503_12_gram1934_checked : box17503_12_gram1934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1933_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1934_run box17503_12_gram1934_left_eq box17503_12_gram1934_right_eq box17503_12_gram1935_checked box17503_12_gram1944_checked

private def box17503_12_gram1947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1933_right.bind (run row17503Orientation.signs 8 0x90626052607165986194608492a39381a251a9419031503186a964a995a853a8a198519886a7a69791a451a495a354a3708340a1849143919381a941a31097a853a891a861a870a8a19891a487a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram1947_run0 : Option (Grid 11) := box17503_12_gram1947_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1947_run0_eq : (box17503_12_gram1933_right.bind (run row17503Orientation.signs 8 0x90626052607165986194608492a39381a251a9419031503186a964a995a853a8a198519886a7a69791a451a495a354a3708340a1849143919381a941a31097a853a891a861a870a8a19891a487a1a981a381a0818031)) = box17503_12_gram1947_run0 := by decide +kernel

private def box17503_12_gram1947_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1947_run0.bind (run row17503Orientation.signs 8 0x90626052607165986194608492a39381a251a9419031503186a964a995a853a8a198519886a7a69791a451a495a354a3708340a1849143919381a941a31097a853a891a861a8))).map Grid.toRows)
private def box17503_12_gram1947_run8 : Option (Grid 11) := box17503_12_gram1947_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1947_run8_eq : (box17503_12_gram1947_run0.bind (run row17503Orientation.signs 8 0x90626052607165986194608492a39381a251a9419031503186a964a995a853a8a198519886a7a69791a451a495a354a3708340a1849143919381a941a31097a853a891a861a8)) = box17503_12_gram1947_run8 := by decide +kernel

private def box17503_12_gram1947_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1947_run8.bind (run row17503Orientation.signs 8 0x90626052607165986194608492a39381a251a9419031503186a964a995a853a8a198519886a7a69791a451a495a354a3708340a18491))).map Grid.toRows)
private def box17503_12_gram1947_run16 : Option (Grid 11) := box17503_12_gram1947_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1947_run16_eq : (box17503_12_gram1947_run8.bind (run row17503Orientation.signs 8 0x90626052607165986194608492a39381a251a9419031503186a964a995a853a8a198519886a7a69791a451a495a354a3708340a18491)) = box17503_12_gram1947_run16 := by decide +kernel

private def box17503_12_gram1947_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1947_run16.bind (run row17503Orientation.signs 8 0x90626052607165986194608492a39381a251a9419031503186a964a995a853a8a198519886a7))).map Grid.toRows)
private def box17503_12_gram1947_run24 : Option (Grid 11) := box17503_12_gram1947_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1947_run24_eq : (box17503_12_gram1947_run16.bind (run row17503Orientation.signs 8 0x90626052607165986194608492a39381a251a9419031503186a964a995a853a8a198519886a7)) = box17503_12_gram1947_run24 := by decide +kernel

private def box17503_12_gram1947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1947_run24.bind (run row17503Orientation.signs 8 0x90626052607165986194608492a39381a251a9419031))).map Grid.toRows)
private def box17503_12_gram1947_run32 : Option (Grid 11) := box17503_12_gram1947_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1947_run32_eq : (box17503_12_gram1947_run24.bind (run row17503Orientation.signs 8 0x90626052607165986194608492a39381a251a9419031)) = box17503_12_gram1947_run32 := by decide +kernel

private def box17503_12_gram1947_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1947_run32.bind (run row17503Orientation.signs 3 0x906260526071))).map Grid.toRows)
private def box17503_12_gram1947_run40 : Option (Grid 11) := box17503_12_gram1947_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1947_run40_eq : (box17503_12_gram1947_run32.bind (run row17503Orientation.signs 3 0x906260526071)) = box17503_12_gram1947_run40 := by decide +kernel

private theorem box17503_12_gram1947_run : box17503_12_gram1933_right.bind (run row17503Orientation.signs 43 0x90626052607165986194608492a39381a251a9419031503186a964a995a853a8a198519886a7a69791a451a495a354a3708340a1849143919381a941a31097a853a891a861a870a8a19891a487a1a981a381a0818031) = box17503_12_gram1947_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x90626052607165986194608492a39381a251a9419031503186a964a995a853a8a198519886a7a69791a451a495a354a3708340a1849143919381a941a31097a853a891a861a870a8a19891a487a1a981a381a0818031 box17503_12_gram1947_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x90626052607165986194608492a39381a251a9419031503186a964a995a853a8a198519886a7a69791a451a495a354a3708340a1849143919381a941a31097a853a891a861a8 box17503_12_gram1947_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x90626052607165986194608492a39381a251a9419031503186a964a995a853a8a198519886a7a69791a451a495a354a3708340a18491 box17503_12_gram1947_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x90626052607165986194608492a39381a251a9419031503186a964a995a853a8a198519886a7 box17503_12_gram1947_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x90626052607165986194608492a39381a251a9419031 box17503_12_gram1947_run32_eq (box17503_12_gram1947_run40_eq)))))

def box17503_12_gram1947 : Tree 11 := .close 43 0x90626052607165986194608492a39381a251a9419031503186a964a995a853a8a198519886a7a69791a451a495a354a3708340a1849143919381a941a31097a853a891a861a870a8a19891a487a1a981a381a0818031
private theorem box17503_12_gram1947_checked : box17503_12_gram1947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1933_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1947_run (by decide +kernel)

def box17503_12_gram1933 : Tree 11 := .split 7 0x91a4a941904191a891a487a140a1 1 8 (175674654394200) box17503_12_gram1934 box17503_12_gram1947
theorem box17503_12_gram1933_checked : box17503_12_gram1933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1932_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1933_run box17503_12_gram1933_left_eq box17503_12_gram1933_right_eq box17503_12_gram1934_checked box17503_12_gram1947_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
