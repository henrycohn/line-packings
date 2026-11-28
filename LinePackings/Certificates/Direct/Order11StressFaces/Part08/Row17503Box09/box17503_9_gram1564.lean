module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram1564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1548_right.bind (run row17503Orientation.signs 8 0x519891a451a4938191a8a08184318031))).map Grid.toRows)
private def box17503_9_gram1564_run0 : Option (Grid 11) := box17503_9_gram1564_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1564_run0_eq : (box17503_9_gram1548_right.bind (run row17503Orientation.signs 8 0x519891a451a4938191a8a08184318031)) = box17503_9_gram1564_run0 := by decide +kernel

private theorem box17503_9_gram1564_run : box17503_9_gram1548_right.bind (run row17503Orientation.signs 8 0x519891a451a4938191a8a08184318031) = box17503_9_gram1564_run0 :=
  box17503_9_gram1564_run0_eq

private def box17503_9_gram1564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1564_run0 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram1564_left : Option (Grid 11) := box17503_9_gram1564_leftRows.map Grid.ofRows
private theorem box17503_9_gram1564_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1564_run0 0 0 1 10 (160793880264098) false = box17503_9_gram1564_left := by decide +kernel

private def box17503_9_gram1564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1564_run0 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram1564_right : Option (Grid 11) := box17503_9_gram1564_rightRows.map Grid.ofRows
private theorem box17503_9_gram1564_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1564_run0 0 0 1 10 (160793880264098) true = box17503_9_gram1564_right := by decide +kernel

private def box17503_9_gram1565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1564_left.bind (run row17503Orientation.signs 8 0x954393a853a891a451a454a14381a31084a140a1a941a031))).map Grid.toRows)
private def box17503_9_gram1565_run0 : Option (Grid 11) := box17503_9_gram1565_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1565_run0_eq : (box17503_9_gram1564_left.bind (run row17503Orientation.signs 8 0x954393a853a891a451a454a14381a31084a140a1a941a031)) = box17503_9_gram1565_run0 := by decide +kernel

private def box17503_9_gram1565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1565_run0.bind (run row17503Orientation.signs 4 0x954393a853a891a4))).map Grid.toRows)
private def box17503_9_gram1565_run8 : Option (Grid 11) := box17503_9_gram1565_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1565_run8_eq : (box17503_9_gram1565_run0.bind (run row17503Orientation.signs 4 0x954393a853a891a4)) = box17503_9_gram1565_run8 := by decide +kernel

private theorem box17503_9_gram1565_run : box17503_9_gram1564_left.bind (run row17503Orientation.signs 12 0x954393a853a891a451a454a14381a31084a140a1a941a031) = box17503_9_gram1565_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x954393a853a891a451a454a14381a31084a140a1a941a031 box17503_9_gram1565_run0_eq (box17503_9_gram1565_run8_eq)

private def box17503_9_gram1565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1565_run8 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1565_left : Option (Grid 11) := box17503_9_gram1565_leftRows.map Grid.ofRows
private theorem box17503_9_gram1565_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1565_run8 0 0 8 10 (-60200535394216) false = box17503_9_gram1565_left := by decide +kernel

private def box17503_9_gram1565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1565_run8 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1565_right : Option (Grid 11) := box17503_9_gram1565_rightRows.map Grid.ofRows
private theorem box17503_9_gram1565_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1565_run8 0 0 8 10 (-60200535394216) true = box17503_9_gram1565_right := by decide +kernel

private def box17503_9_gram1566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1565_left.bind (run row17503Orientation.signs 8 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a832a882a5a285a251a9419031213032a882a58295a28591a46194321064a995a893a892a882959285a251a941215095a882a591a451a454a1a251a9412150a31091a861a851a850a886a787a150a1a081))).map Grid.toRows)
private def box17503_9_gram1566_run0 : Option (Grid 11) := box17503_9_gram1566_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1566_run0_eq : (box17503_9_gram1565_left.bind (run row17503Orientation.signs 8 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a832a882a5a285a251a9419031213032a882a58295a28591a46194321064a995a893a892a882959285a251a941215095a882a591a451a454a1a251a9412150a31091a861a851a850a886a787a150a1a081)) = box17503_9_gram1566_run0 := by decide +kernel

private def box17503_9_gram1566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1566_run0.bind (run row17503Orientation.signs 8 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a832a882a5a285a251a9419031213032a882a58295a28591a46194321064a995a893a892a882959285a251a941215095a882a591a451a454a1a251a9412150a310))).map Grid.toRows)
private def box17503_9_gram1566_run8 : Option (Grid 11) := box17503_9_gram1566_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1566_run8_eq : (box17503_9_gram1566_run0.bind (run row17503Orientation.signs 8 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a832a882a5a285a251a9419031213032a882a58295a28591a46194321064a995a893a892a882959285a251a941215095a882a591a451a454a1a251a9412150a310)) = box17503_9_gram1566_run8 := by decide +kernel

private def box17503_9_gram1566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1566_run8.bind (run row17503Orientation.signs 8 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a832a882a5a285a251a9419031213032a882a58295a28591a46194321064a995a893a892a882959285a251a941215095a8))).map Grid.toRows)
private def box17503_9_gram1566_run16 : Option (Grid 11) := box17503_9_gram1566_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1566_run16_eq : (box17503_9_gram1566_run8.bind (run row17503Orientation.signs 8 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a832a882a5a285a251a9419031213032a882a58295a28591a46194321064a995a893a892a882959285a251a941215095a8)) = box17503_9_gram1566_run16 := by decide +kernel

private def box17503_9_gram1566_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1566_run16.bind (run row17503Orientation.signs 8 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a832a882a5a285a251a9419031213032a882a58295a28591a46194321064a995a8))).map Grid.toRows)
private def box17503_9_gram1566_run24 : Option (Grid 11) := box17503_9_gram1566_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1566_run24_eq : (box17503_9_gram1566_run16.bind (run row17503Orientation.signs 8 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a832a882a5a285a251a9419031213032a882a58295a28591a46194321064a995a8)) = box17503_9_gram1566_run24 := by decide +kernel

private def box17503_9_gram1566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1566_run24.bind (run row17503Orientation.signs 8 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a832a882a5a285a251a9419031213032a8))).map Grid.toRows)
private def box17503_9_gram1566_run32 : Option (Grid 11) := box17503_9_gram1566_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1566_run32_eq : (box17503_9_gram1566_run24.bind (run row17503Orientation.signs 8 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a832a882a5a285a251a9419031213032a8)) = box17503_9_gram1566_run32 := by decide +kernel

private def box17503_9_gram1566_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1566_run32.bind (run row17503Orientation.signs 8 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a8))).map Grid.toRows)
private def box17503_9_gram1566_run40 : Option (Grid 11) := box17503_9_gram1566_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1566_run40_eq : (box17503_9_gram1566_run32.bind (run row17503Orientation.signs 8 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a8)) = box17503_9_gram1566_run40 := by decide +kernel

private def box17503_9_gram1566_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1566_run40.bind (run row17503Orientation.signs 8 0x60946054409360929052605292a16451a251a94190316521502191302130321032a865985098))).map Grid.toRows)
private def box17503_9_gram1566_run48 : Option (Grid 11) := box17503_9_gram1566_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1566_run48_eq : (box17503_9_gram1566_run40.bind (run row17503Orientation.signs 8 0x60946054409360929052605292a16451a251a94190316521502191302130321032a865985098)) = box17503_9_gram1566_run48 := by decide +kernel

private def box17503_9_gram1566_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1566_run48.bind (run row17503Orientation.signs 8 0x60946054409360929052605292a16451a251a9419031))).map Grid.toRows)
private def box17503_9_gram1566_run56 : Option (Grid 11) := box17503_9_gram1566_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1566_run56_eq : (box17503_9_gram1566_run48.bind (run row17503Orientation.signs 8 0x60946054409360929052605292a16451a251a9419031)) = box17503_9_gram1566_run56 := by decide +kernel

private def box17503_9_gram1566_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1566_run56.bind (run row17503Orientation.signs 3 0x609460544093))).map Grid.toRows)
private def box17503_9_gram1566_run64 : Option (Grid 11) := box17503_9_gram1566_run64Rows.map Grid.ofRows
private theorem box17503_9_gram1566_run64_eq : (box17503_9_gram1566_run56.bind (run row17503Orientation.signs 3 0x609460544093)) = box17503_9_gram1566_run64 := by decide +kernel

private theorem box17503_9_gram1566_run : box17503_9_gram1565_left.bind (run row17503Orientation.signs 67 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a832a882a5a285a251a9419031213032a882a58295a28591a46194321064a995a893a892a882959285a251a941215095a882a591a451a454a1a251a9412150a31091a861a851a850a886a787a150a1a081) = box17503_9_gram1566_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a832a882a5a285a251a9419031213032a882a58295a28591a46194321064a995a893a892a882959285a251a941215095a882a591a451a454a1a251a9412150a31091a861a851a850a886a787a150a1a081 box17503_9_gram1566_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a832a882a5a285a251a9419031213032a882a58295a28591a46194321064a995a893a892a882959285a251a941215095a882a591a451a454a1a251a9412150a310 box17503_9_gram1566_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a832a882a5a285a251a9419031213032a882a58295a28591a46194321064a995a893a892a882959285a251a941215095a8 box17503_9_gram1566_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a832a882a5a285a251a9419031213032a882a58295a28591a46194321064a995a8 box17503_9_gram1566_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a832a882a5a285a251a9419031213032a8 box17503_9_gram1566_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a8 box17503_9_gram1566_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x60946054409360929052605292a16451a251a94190316521502191302130321032a865985098 box17503_9_gram1566_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x60946054409360929052605292a16451a251a9419031 box17503_9_gram1566_run56_eq (box17503_9_gram1566_run64_eq))))))))

def box17503_9_gram1566 : Tree 11 := .close 67 0x60946054409360929052605292a16451a251a94190316521502191302130321032a86598509882a58295905292a1a2512130321095a832a882a5a285a251a9419031213032a882a58295a28591a46194321064a995a893a892a882959285a251a941215095a882a591a451a454a1a251a9412150a31091a861a851a850a886a787a150a1a081
private theorem box17503_9_gram1566_checked : box17503_9_gram1566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1565_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1566_run (by decide +kernel)

private def box17503_9_gram1567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1565_right.bind (run row17503Orientation.signs 8 0x93a884a582a554a1a251a94191a451a4954354a1a94191a851a8))).map Grid.toRows)
private def box17503_9_gram1567_run0 : Option (Grid 11) := box17503_9_gram1567_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1567_run0_eq : (box17503_9_gram1565_right.bind (run row17503Orientation.signs 8 0x93a884a582a554a1a251a94191a451a4954354a1a94191a851a8)) = box17503_9_gram1567_run0 := by decide +kernel

private def box17503_9_gram1567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1567_run0.bind (run row17503Orientation.signs 5 0x93a884a582a554a1a251))).map Grid.toRows)
private def box17503_9_gram1567_run8 : Option (Grid 11) := box17503_9_gram1567_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1567_run8_eq : (box17503_9_gram1567_run0.bind (run row17503Orientation.signs 5 0x93a884a582a554a1a251)) = box17503_9_gram1567_run8 := by decide +kernel

private theorem box17503_9_gram1567_run : box17503_9_gram1565_right.bind (run row17503Orientation.signs 13 0x93a884a582a554a1a251a94191a451a4954354a1a94191a851a8) = box17503_9_gram1567_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a884a582a554a1a251a94191a451a4954354a1a94191a851a8 box17503_9_gram1567_run0_eq (box17503_9_gram1567_run8_eq)

private def box17503_9_gram1567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1567_run8 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1567_left : Option (Grid 11) := box17503_9_gram1567_leftRows.map Grid.ofRows
private theorem box17503_9_gram1567_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1567_run8 0 0 1 8 (186321595754437) false = box17503_9_gram1567_left := by decide +kernel

private def box17503_9_gram1567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1567_run8 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1567_right : Option (Grid 11) := box17503_9_gram1567_rightRows.map Grid.ofRows
private theorem box17503_9_gram1567_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1567_run8 0 0 1 8 (186321595754437) true = box17503_9_gram1567_right := by decide +kernel

private def box17503_9_gram1568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1567_left.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295a2856194a943a251215064a995a893a850988295928591a451a4a943905254a1903195a893a892a882a58295928591a451a4a94354a14381a25195a893a851a850a8a94384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram1568_run0 : Option (Grid 11) := box17503_9_gram1568_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1568_run0_eq : (box17503_9_gram1567_left.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295a2856194a943a251215064a995a893a850988295928591a451a4a943905254a1903195a893a892a882a58295928591a451a4a94354a14381a25195a893a851a850a8a94384a150a1a3814381a0818031)) = box17503_9_gram1568_run0 := by decide +kernel

private def box17503_9_gram1568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1568_run0.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295a2856194a943a251215064a995a893a850988295928591a451a4a943905254a1903195a893a892a882a58295928591a451a4a94354a14381a25195a893a851a8))).map Grid.toRows)
private def box17503_9_gram1568_run8 : Option (Grid 11) := box17503_9_gram1568_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1568_run8_eq : (box17503_9_gram1568_run0.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295a2856194a943a251215064a995a893a850988295928591a451a4a943905254a1903195a893a892a882a58295928591a451a4a94354a14381a25195a893a851a8)) = box17503_9_gram1568_run8 := by decide +kernel

private def box17503_9_gram1568_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1568_run8.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295a2856194a943a251215064a995a893a850988295928591a451a4a943905254a1903195a893a892a882a58295928591a4))).map Grid.toRows)
private def box17503_9_gram1568_run16 : Option (Grid 11) := box17503_9_gram1568_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1568_run16_eq : (box17503_9_gram1568_run8.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295a2856194a943a251215064a995a893a850988295928591a451a4a943905254a1903195a893a892a882a58295928591a4)) = box17503_9_gram1568_run16 := by decide +kernel

private def box17503_9_gram1568_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1568_run16.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295a2856194a943a251215064a995a893a850988295928591a451a4a943905254a1))).map Grid.toRows)
private def box17503_9_gram1568_run24 : Option (Grid 11) := box17503_9_gram1568_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1568_run24_eq : (box17503_9_gram1568_run16.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295a2856194a943a251215064a995a893a850988295928591a451a4a943905254a1)) = box17503_9_gram1568_run24 := by decide +kernel

private def box17503_9_gram1568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1568_run24.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295a2856194a943a251215064a995a893a8))).map Grid.toRows)
private def box17503_9_gram1568_run32 : Option (Grid 11) := box17503_9_gram1568_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1568_run32_eq : (box17503_9_gram1568_run24.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295a2856194a943a251215064a995a893a8)) = box17503_9_gram1568_run32 := by decide +kernel

private def box17503_9_gram1568_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1568_run32.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295))).map Grid.toRows)
private def box17503_9_gram1568_run40 : Option (Grid 11) := box17503_9_gram1568_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1568_run40_eq : (box17503_9_gram1568_run32.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295)) = box17503_9_gram1568_run40 := by decide +kernel

private def box17503_9_gram1568_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1568_run40.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a251))).map Grid.toRows)
private def box17503_9_gram1568_run48 : Option (Grid 11) := box17503_9_gram1568_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1568_run48_eq : (box17503_9_gram1568_run40.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a251)) = box17503_9_gram1568_run48 := by decide +kernel

private def box17503_9_gram1568_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1568_run48.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8))).map Grid.toRows)
private def box17503_9_gram1568_run56 : Option (Grid 11) := box17503_9_gram1568_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1568_run56_eq : (box17503_9_gram1568_run48.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8)) = box17503_9_gram1568_run56 := by decide +kernel

private def box17503_9_gram1568_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1568_run56.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a561529052))).map Grid.toRows)
private def box17503_9_gram1568_run64 : Option (Grid 11) := box17503_9_gram1568_run64Rows.map Grid.ofRows
private theorem box17503_9_gram1568_run64_eq : (box17503_9_gram1568_run56.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a561529052)) = box17503_9_gram1568_run64 := by decide +kernel

private def box17503_9_gram1568_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1568_run64.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a941903165215021))).map Grid.toRows)
private def box17503_9_gram1568_run72 : Option (Grid 11) := box17503_9_gram1568_run72Rows.map Grid.ofRows
private theorem box17503_9_gram1568_run72_eq : (box17503_9_gram1568_run64.bind (run row17503Orientation.signs 8 0x6094605460929052605292a16451a251a941903165215021)) = box17503_9_gram1568_run72 := by decide +kernel

private def box17503_9_gram1568_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1568_run72.bind (run row17503Orientation.signs 4 0x6094605460929052))).map Grid.toRows)
private def box17503_9_gram1568_run80 : Option (Grid 11) := box17503_9_gram1568_run80Rows.map Grid.ofRows
private theorem box17503_9_gram1568_run80_eq : (box17503_9_gram1568_run72.bind (run row17503Orientation.signs 4 0x6094605460929052)) = box17503_9_gram1568_run80 := by decide +kernel

private theorem box17503_9_gram1568_run : box17503_9_gram1567_left.bind (run row17503Orientation.signs 84 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295a2856194a943a251215064a995a893a850988295928591a451a4a943905254a1903195a893a892a882a58295928591a451a4a94354a14381a25195a893a851a850a8a94384a150a1a3814381a0818031) = box17503_9_gram1568_run80 :=
  run_from_eq row17503Orientation.signs 8 76 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295a2856194a943a251215064a995a893a850988295928591a451a4a943905254a1903195a893a892a882a58295928591a451a4a94354a14381a25195a893a851a850a8a94384a150a1a3814381a0818031 box17503_9_gram1568_run0_eq (run_from_eq row17503Orientation.signs 8 68 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295a2856194a943a251215064a995a893a850988295928591a451a4a943905254a1903195a893a892a882a58295928591a451a4a94354a14381a25195a893a851a8 box17503_9_gram1568_run8_eq (run_from_eq row17503Orientation.signs 8 60 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295a2856194a943a251215064a995a893a850988295928591a451a4a943905254a1903195a893a892a882a58295928591a4 box17503_9_gram1568_run16_eq (run_from_eq row17503Orientation.signs 8 52 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295a2856194a943a251215064a995a893a850988295928591a451a4a943905254a1 box17503_9_gram1568_run24_eq (run_from_eq row17503Orientation.signs 8 44 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295a2856194a943a251215064a995a893a8 box17503_9_gram1568_run32_eq (run_from_eq row17503Orientation.signs 8 36 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295 box17503_9_gram1568_run40_eq (run_from_eq row17503Orientation.signs 8 28 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a251 box17503_9_gram1568_run48_eq (run_from_eq row17503Orientation.signs 8 20 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8 box17503_9_gram1568_run56_eq (run_from_eq row17503Orientation.signs 8 12 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a561529052 box17503_9_gram1568_run64_eq (run_from_eq row17503Orientation.signs 8 4 0x6094605460929052605292a16451a251a941903165215021 box17503_9_gram1568_run72_eq (box17503_9_gram1568_run80_eq))))))))))

def box17503_9_gram1568 : Tree 11 := .close 84 0x6094605460929052605292a16451a251a94190316521502191802130321032a8509882a56152905292a1a2519031502191302130321032a8659882a58295a28591a4905292a1a25190312130321095a893a832a882a58295a2856194a943a251215064a995a893a850988295928591a451a4a943905254a1903195a893a892a882a58295928591a451a4a94354a14381a25195a893a851a850a8a94384a150a1a3814381a0818031
private theorem box17503_9_gram1568_checked : box17503_9_gram1568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1567_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1568_run (by decide +kernel)

private def box17503_9_gram1569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1567_right.bind (run row17503Orientation.signs 8 0x312021a991a43294a293a943a25142512130321032a993a892a882a5829592a3a94354a14351a251215095a893a853a851a850a8a94350a1a3814381a081))).map Grid.toRows)
private def box17503_9_gram1569_run0 : Option (Grid 11) := box17503_9_gram1569_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1569_run0_eq : (box17503_9_gram1567_right.bind (run row17503Orientation.signs 8 0x312021a991a43294a293a943a25142512130321032a993a892a882a5829592a3a94354a14351a251215095a893a853a851a850a8a94350a1a3814381a081)) = box17503_9_gram1569_run0 := by decide +kernel

private def box17503_9_gram1569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1569_run0.bind (run row17503Orientation.signs 8 0x312021a991a43294a293a943a25142512130321032a993a892a882a5829592a3a94354a14351a251215095a893a8))).map Grid.toRows)
private def box17503_9_gram1569_run8 : Option (Grid 11) := box17503_9_gram1569_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1569_run8_eq : (box17503_9_gram1569_run0.bind (run row17503Orientation.signs 8 0x312021a991a43294a293a943a25142512130321032a993a892a882a5829592a3a94354a14351a251215095a893a8)) = box17503_9_gram1569_run8 := by decide +kernel

private def box17503_9_gram1569_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1569_run8.bind (run row17503Orientation.signs 8 0x312021a991a43294a293a943a25142512130321032a993a892a882a58295))).map Grid.toRows)
private def box17503_9_gram1569_run16 : Option (Grid 11) := box17503_9_gram1569_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1569_run16_eq : (box17503_9_gram1569_run8.bind (run row17503Orientation.signs 8 0x312021a991a43294a293a943a25142512130321032a993a892a882a58295)) = box17503_9_gram1569_run16 := by decide +kernel

private def box17503_9_gram1569_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1569_run16.bind (run row17503Orientation.signs 7 0x312021a991a43294a293a943a251))).map Grid.toRows)
private def box17503_9_gram1569_run24 : Option (Grid 11) := box17503_9_gram1569_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1569_run24_eq : (box17503_9_gram1569_run16.bind (run row17503Orientation.signs 7 0x312021a991a43294a293a943a251)) = box17503_9_gram1569_run24 := by decide +kernel

private theorem box17503_9_gram1569_run : box17503_9_gram1567_right.bind (run row17503Orientation.signs 31 0x312021a991a43294a293a943a25142512130321032a993a892a882a5829592a3a94354a14351a251215095a893a853a851a850a8a94350a1a3814381a081) = box17503_9_gram1569_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x312021a991a43294a293a943a25142512130321032a993a892a882a5829592a3a94354a14351a251215095a893a853a851a850a8a94350a1a3814381a081 box17503_9_gram1569_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x312021a991a43294a293a943a25142512130321032a993a892a882a5829592a3a94354a14351a251215095a893a8 box17503_9_gram1569_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x312021a991a43294a293a943a25142512130321032a993a892a882a58295 box17503_9_gram1569_run16_eq (box17503_9_gram1569_run24_eq)))

def box17503_9_gram1569 : Tree 11 := .close 31 0x312021a991a43294a293a943a25142512130321032a993a892a882a5829592a3a94354a14351a251215095a893a853a851a850a8a94350a1a3814381a081
private theorem box17503_9_gram1569_checked : box17503_9_gram1569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1567_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1569_run (by decide +kernel)

def box17503_9_gram1567 : Tree 11 := .split 13 0x93a884a582a554a1a251a94191a451a4954354a1a94191a851a8 1 8 (186321595754437) box17503_9_gram1568 box17503_9_gram1569
private theorem box17503_9_gram1567_checked : box17503_9_gram1567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1565_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1567_run box17503_9_gram1567_left_eq box17503_9_gram1567_right_eq box17503_9_gram1568_checked box17503_9_gram1569_checked

def box17503_9_gram1565 : Tree 11 := .split 12 0x954393a853a891a451a454a14381a31084a140a1a941a031 8 10 (-60200535394216) box17503_9_gram1566 box17503_9_gram1567
private theorem box17503_9_gram1565_checked : box17503_9_gram1565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1564_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1565_run box17503_9_gram1565_left_eq box17503_9_gram1565_right_eq box17503_9_gram1566_checked box17503_9_gram1567_checked

private def box17503_9_gram1570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1564_right.bind (run row17503Orientation.signs 8 0x64a991a451a475a154a1a941519891a4a9419541a31091a891a451a454a150a1a081a941a031))).map Grid.toRows)
private def box17503_9_gram1570_run0 : Option (Grid 11) := box17503_9_gram1570_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1570_run0_eq : (box17503_9_gram1564_right.bind (run row17503Orientation.signs 8 0x64a991a451a475a154a1a941519891a4a9419541a31091a891a451a454a150a1a081a941a031)) = box17503_9_gram1570_run0 := by decide +kernel

private def box17503_9_gram1570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1570_run0.bind (run row17503Orientation.signs 8 0x64a991a451a475a154a1a941519891a4a9419541a310))).map Grid.toRows)
private def box17503_9_gram1570_run8 : Option (Grid 11) := box17503_9_gram1570_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1570_run8_eq : (box17503_9_gram1570_run0.bind (run row17503Orientation.signs 8 0x64a991a451a475a154a1a941519891a4a9419541a310)) = box17503_9_gram1570_run8 := by decide +kernel

private def box17503_9_gram1570_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1570_run8.bind (run row17503Orientation.signs 3 0x64a991a451a4))).map Grid.toRows)
private def box17503_9_gram1570_run16 : Option (Grid 11) := box17503_9_gram1570_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1570_run16_eq : (box17503_9_gram1570_run8.bind (run row17503Orientation.signs 3 0x64a991a451a4)) = box17503_9_gram1570_run16 := by decide +kernel

private theorem box17503_9_gram1570_run : box17503_9_gram1564_right.bind (run row17503Orientation.signs 19 0x64a991a451a475a154a1a941519891a4a9419541a31091a891a451a454a150a1a081a941a031) = box17503_9_gram1570_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x64a991a451a475a154a1a941519891a4a9419541a31091a891a451a454a150a1a081a941a031 box17503_9_gram1570_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x64a991a451a475a154a1a941519891a4a9419541a310 box17503_9_gram1570_run8_eq (box17503_9_gram1570_run16_eq))

private def box17503_9_gram1570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1570_run16 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1570_left : Option (Grid 11) := box17503_9_gram1570_leftRows.map Grid.ofRows
private theorem box17503_9_gram1570_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1570_run16 0 0 8 10 (-60200535394216) false = box17503_9_gram1570_left := by decide +kernel

private def box17503_9_gram1570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1570_run16 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1570_right : Option (Grid 11) := box17503_9_gram1570_rightRows.map Grid.ofRows
private theorem box17503_9_gram1570_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1570_run16 0 0 8 10 (-60200535394216) true = box17503_9_gram1570_right := by decide +kernel

private def box17503_9_gram1571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1570_left.bind (run row17503Orientation.signs 8 0x312032a921a993a891a492a3a293a251a9412150a31093a891a851a850a8a081))).map Grid.toRows)
private def box17503_9_gram1571_run0 : Option (Grid 11) := box17503_9_gram1571_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1571_run0_eq : (box17503_9_gram1570_left.bind (run row17503Orientation.signs 8 0x312032a921a993a891a492a3a293a251a9412150a31093a891a851a850a8a081)) = box17503_9_gram1571_run0 := by decide +kernel

private def box17503_9_gram1571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1571_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a492a3a293a251))).map Grid.toRows)
private def box17503_9_gram1571_run8 : Option (Grid 11) := box17503_9_gram1571_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1571_run8_eq : (box17503_9_gram1571_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a492a3a293a251)) = box17503_9_gram1571_run8 := by decide +kernel

private theorem box17503_9_gram1571_run : box17503_9_gram1570_left.bind (run row17503Orientation.signs 16 0x312032a921a993a891a492a3a293a251a9412150a31093a891a851a850a8a081) = box17503_9_gram1571_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x312032a921a993a891a492a3a293a251a9412150a31093a891a851a850a8a081 box17503_9_gram1571_run0_eq (box17503_9_gram1571_run8_eq)

def box17503_9_gram1571 : Tree 11 := .close 16 0x312032a921a993a891a492a3a293a251a9412150a31093a891a851a850a8a081
private theorem box17503_9_gram1571_checked : box17503_9_gram1571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1570_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1571_run (by decide +kernel)

private def box17503_9_gram1572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1570_right.bind (run row17503Orientation.signs 8 0x3210219691a432946194615292a164514251a94165212130321032a86598429682a58295619492a165714351a251215095a893a853a891a861a851a850a8))).map Grid.toRows)
private def box17503_9_gram1572_run0 : Option (Grid 11) := box17503_9_gram1572_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1572_run0_eq : (box17503_9_gram1570_right.bind (run row17503Orientation.signs 8 0x3210219691a432946194615292a164514251a94165212130321032a86598429682a58295619492a165714351a251215095a893a853a891a861a851a850a8)) = box17503_9_gram1572_run0 := by decide +kernel

private def box17503_9_gram1572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1572_run0.bind (run row17503Orientation.signs 8 0x3210219691a432946194615292a164514251a94165212130321032a86598429682a58295619492a165714351a251))).map Grid.toRows)
private def box17503_9_gram1572_run8 : Option (Grid 11) := box17503_9_gram1572_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1572_run8_eq : (box17503_9_gram1572_run0.bind (run row17503Orientation.signs 8 0x3210219691a432946194615292a164514251a94165212130321032a86598429682a58295619492a165714351a251)) = box17503_9_gram1572_run8 := by decide +kernel

private def box17503_9_gram1572_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1572_run8.bind (run row17503Orientation.signs 8 0x3210219691a432946194615292a164514251a94165212130321032a86598))).map Grid.toRows)
private def box17503_9_gram1572_run16 : Option (Grid 11) := box17503_9_gram1572_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1572_run16_eq : (box17503_9_gram1572_run8.bind (run row17503Orientation.signs 8 0x3210219691a432946194615292a164514251a94165212130321032a86598)) = box17503_9_gram1572_run16 := by decide +kernel

private def box17503_9_gram1572_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1572_run16.bind (run row17503Orientation.signs 7 0x3210219691a432946194615292a1))).map Grid.toRows)
private def box17503_9_gram1572_run24 : Option (Grid 11) := box17503_9_gram1572_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1572_run24_eq : (box17503_9_gram1572_run16.bind (run row17503Orientation.signs 7 0x3210219691a432946194615292a1)) = box17503_9_gram1572_run24 := by decide +kernel

private theorem box17503_9_gram1572_run : box17503_9_gram1570_right.bind (run row17503Orientation.signs 31 0x3210219691a432946194615292a164514251a94165212130321032a86598429682a58295619492a165714351a251215095a893a853a891a861a851a850a8) = box17503_9_gram1572_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x3210219691a432946194615292a164514251a94165212130321032a86598429682a58295619492a165714351a251215095a893a853a891a861a851a850a8 box17503_9_gram1572_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x3210219691a432946194615292a164514251a94165212130321032a86598429682a58295619492a165714351a251 box17503_9_gram1572_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x3210219691a432946194615292a164514251a94165212130321032a86598 box17503_9_gram1572_run16_eq (box17503_9_gram1572_run24_eq)))

def box17503_9_gram1572 : Tree 11 := .close 31 0x3210219691a432946194615292a164514251a94165212130321032a86598429682a58295619492a165714351a251215095a893a853a891a861a851a850a8
private theorem box17503_9_gram1572_checked : box17503_9_gram1572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1570_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1572_run (by decide +kernel)

def box17503_9_gram1570 : Tree 11 := .split 19 0x64a991a451a475a154a1a941519891a4a9419541a31091a891a451a454a150a1a081a941a031 8 10 (-60200535394216) box17503_9_gram1571 box17503_9_gram1572
private theorem box17503_9_gram1570_checked : box17503_9_gram1570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1564_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1570_run box17503_9_gram1570_left_eq box17503_9_gram1570_right_eq box17503_9_gram1571_checked box17503_9_gram1572_checked

def box17503_9_gram1564 : Tree 11 := .split 8 0x519891a451a4938191a8a08184318031 1 10 (160793880264098) box17503_9_gram1565 box17503_9_gram1570
theorem box17503_9_gram1564_checked : box17503_9_gram1564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1548_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1564_run box17503_9_gram1564_left_eq box17503_9_gram1564_right_eq box17503_9_gram1565_checked box17503_9_gram1570_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
