module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.Bounds

/-! # Gram checks for row 30664 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30664_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram5_left.bind (run row30664Orientation.signs 3 0x527675966472))).map Grid.toRows)
private def box30664_12_gram6_run0 : Option (Grid 12) := box30664_12_gram6_run0Rows.map Grid.ofRows
private theorem box30664_12_gram6_run0_eq : (box30664_12_gram5_left.bind (run row30664Orientation.signs 3 0x527675966472)) = box30664_12_gram6_run0 := by decide +kernel

private theorem box30664_12_gram6_run : box30664_12_gram5_left.bind (run row30664Orientation.signs 3 0x527675966472) = box30664_12_gram6_run0 :=
  box30664_12_gram6_run0_eq

private def box30664_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram6_run0 0 0 9 11 (-190007882113390) false).map Grid.toRows)
private def box30664_12_gram6_left : Option (Grid 12) := box30664_12_gram6_leftRows.map Grid.ofRows
private theorem box30664_12_gram6_left_eq : splitChild? row30664Orientation.signs box30664_12_gram6_run0 0 0 9 11 (-190007882113390) false = box30664_12_gram6_left := by decide +kernel

private def box30664_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram6_run0 0 0 9 11 (-190007882113390) true).map Grid.toRows)
private def box30664_12_gram6_right : Option (Grid 12) := box30664_12_gram6_rightRows.map Grid.ofRows
private theorem box30664_12_gram6_right_eq : splitChild? row30664Orientation.signs box30664_12_gram6_run0 0 0 9 11 (-190007882113390) true = box30664_12_gram6_right := by decide +kernel

private def box30664_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram6_left.bind (run row30664Orientation.signs 2 0xb3a9b596))).map Grid.toRows)
private def box30664_12_gram7_run0 : Option (Grid 12) := box30664_12_gram7_run0Rows.map Grid.ofRows
private theorem box30664_12_gram7_run0_eq : (box30664_12_gram6_left.bind (run row30664Orientation.signs 2 0xb3a9b596)) = box30664_12_gram7_run0 := by decide +kernel

private theorem box30664_12_gram7_run : box30664_12_gram6_left.bind (run row30664Orientation.signs 2 0xb3a9b596) = box30664_12_gram7_run0 :=
  box30664_12_gram7_run0_eq

private def box30664_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram7_run0 0 0 6 7 (86070898733550) false).map Grid.toRows)
private def box30664_12_gram7_left : Option (Grid 12) := box30664_12_gram7_leftRows.map Grid.ofRows
private theorem box30664_12_gram7_left_eq : splitChild? row30664Orientation.signs box30664_12_gram7_run0 0 0 6 7 (86070898733550) false = box30664_12_gram7_left := by decide +kernel

private def box30664_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram7_run0 0 0 6 7 (86070898733550) true).map Grid.toRows)
private def box30664_12_gram7_right : Option (Grid 12) := box30664_12_gram7_rightRows.map Grid.ofRows
private theorem box30664_12_gram7_right_eq : splitChild? row30664Orientation.signs box30664_12_gram7_run0 0 0 6 7 (86070898733550) true = box30664_12_gram7_right := by decide +kernel

private def box30664_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram7_left.bind (run row30664Orientation.signs 4 0x82a5a2b652b6b276))).map Grid.toRows)
private def box30664_12_gram8_run0 : Option (Grid 12) := box30664_12_gram8_run0Rows.map Grid.ofRows
private theorem box30664_12_gram8_run0_eq : (box30664_12_gram7_left.bind (run row30664Orientation.signs 4 0x82a5a2b652b6b276)) = box30664_12_gram8_run0 := by decide +kernel

private theorem box30664_12_gram8_run : box30664_12_gram7_left.bind (run row30664Orientation.signs 4 0x82a5a2b652b6b276) = box30664_12_gram8_run0 :=
  box30664_12_gram8_run0_eq

private def box30664_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram8_run0 0 0 9 11 (-199853369881415) false).map Grid.toRows)
private def box30664_12_gram8_left : Option (Grid 12) := box30664_12_gram8_leftRows.map Grid.ofRows
private theorem box30664_12_gram8_left_eq : splitChild? row30664Orientation.signs box30664_12_gram8_run0 0 0 9 11 (-199853369881415) false = box30664_12_gram8_left := by decide +kernel

private def box30664_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram8_run0 0 0 9 11 (-199853369881415) true).map Grid.toRows)
private def box30664_12_gram8_right : Option (Grid 12) := box30664_12_gram8_rightRows.map Grid.ofRows
private theorem box30664_12_gram8_right_eq : splitChild? row30664Orientation.signs box30664_12_gram8_run0 0 0 9 11 (-199853369881415) true = box30664_12_gram8_right := by decide +kernel

private def box30664_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram8_left.bind (run row30664Orientation.signs 32 0xa2b586a590a3a863a59263a96197a6b5a2b586a5a0b3a863a592b152b052a05263a9a6b5a2b586a57194a8635092a6b9a5b963b9b3a997b653b692b652b6b596b195))).map Grid.toRows)
private def box30664_12_gram9_run0 : Option (Grid 12) := box30664_12_gram9_run0Rows.map Grid.ofRows
private theorem box30664_12_gram9_run0_eq : (box30664_12_gram8_left.bind (run row30664Orientation.signs 32 0xa2b586a590a3a863a59263a96197a6b5a2b586a5a0b3a863a592b152b052a05263a9a6b5a2b586a57194a8635092a6b9a5b963b9b3a997b653b692b652b6b596b195)) = box30664_12_gram9_run0 := by decide +kernel

private def box30664_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram9_run0.bind (run row30664Orientation.signs 1 0xa2b5))).map Grid.toRows)
private def box30664_12_gram9_run32 : Option (Grid 12) := box30664_12_gram9_run32Rows.map Grid.ofRows
private theorem box30664_12_gram9_run32_eq : (box30664_12_gram9_run0.bind (run row30664Orientation.signs 1 0xa2b5)) = box30664_12_gram9_run32 := by decide +kernel

private theorem box30664_12_gram9_run : box30664_12_gram8_left.bind (run row30664Orientation.signs 33 0xa2b586a590a3a863a59263a96197a6b5a2b586a5a0b3a863a592b152b052a05263a9a6b5a2b586a57194a8635092a6b9a5b963b9b3a997b653b692b652b6b596b195) = box30664_12_gram9_run32 :=
  run_from_eq row30664Orientation.signs 32 1 0xa2b586a590a3a863a59263a96197a6b5a2b586a5a0b3a863a592b152b052a05263a9a6b5a2b586a57194a8635092a6b9a5b963b9b3a997b653b692b652b6b596b195 box30664_12_gram9_run0_eq (box30664_12_gram9_run32_eq)

private def box30664_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram9_run32 0 0 6 7 (80451446055555) false).map Grid.toRows)
private def box30664_12_gram9_left : Option (Grid 12) := box30664_12_gram9_leftRows.map Grid.ofRows
private theorem box30664_12_gram9_left_eq : splitChild? row30664Orientation.signs box30664_12_gram9_run32 0 0 6 7 (80451446055555) false = box30664_12_gram9_left := by decide +kernel

private def box30664_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram9_run32 0 0 6 7 (80451446055555) true).map Grid.toRows)
private def box30664_12_gram9_right : Option (Grid 12) := box30664_12_gram9_rightRows.map Grid.ofRows
private theorem box30664_12_gram9_right_eq : splitChild? row30664Orientation.signs box30664_12_gram9_run32 0 0 6 7 (80451446055555) true = box30664_12_gram9_right := by decide +kernel

private def box30664_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram9_left.bind (run row30664Orientation.signs 32 0x97419731719091703170713094ba319773b67386b476869571a47094a7b370b3a1939873b4736473907398537062b052905260524391409164515041973131b0b190532094ba54ba53b863b740b7319773b632b67386b876b47686a586959165719470b39873b473b1736173b0739073b863a86394a27062b05260526451504131b043ba63b764974297409773b67386b47686a58695719470b390a39873b473b1736173a86394a254a2a592b052a05264515041312043ba32a963b7649742972197409773b67386b476a2b561b586a586959165719470b390a39873b473b1736173a86394a254a2a5927192b052a052645150412190312032a963b7b4a7439761972197409773b67386a2b586a5916571a4a7b39073a86354a2a792a592709263b764974297619797b673b692b652b673869876b276a165))).map Grid.toRows)
private def box30664_12_gram10_run0 : Option (Grid 12) := box30664_12_gram10_run0Rows.map Grid.ofRows
private theorem box30664_12_gram10_run0_eq : (box30664_12_gram9_left.bind (run row30664Orientation.signs 32 0x97419731719091703170713094ba319773b67386b476869571a47094a7b370b3a1939873b4736473907398537062b052905260524391409164515041973131b0b190532094ba54ba53b863b740b7319773b632b67386b876b47686a586959165719470b39873b473b1736173b0739073b863a86394a27062b05260526451504131b043ba63b764974297409773b67386b47686a58695719470b390a39873b473b1736173a86394a254a2a592b052a05264515041312043ba32a963b7649742972197409773b67386b476a2b561b586a586959165719470b390a39873b473b1736173a86394a254a2a5927192b052a052645150412190312032a963b7b4a7439761972197409773b67386a2b586a5916571a4a7b39073a86354a2a792a592709263b764974297619797b673b692b652b673869876b276a165)) = box30664_12_gram10_run0 := by decide +kernel

private def box30664_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram10_run0.bind (run row30664Orientation.signs 32 0x97419731719091703170713094ba319773b67386b476869571a47094a7b370b3a1939873b4736473907398537062b052905260524391409164515041973131b0b190532094ba54ba53b863b740b7319773b632b67386b876b47686a586959165719470b39873b473b1736173b0739073b863a86394a27062b05260526451504131b043ba63b764974297409773b67386b47686a58695719470b390a39873b473b1736173a86394a254a2a592b052a05264515041312043ba32a963b7649742972197409773b67386b476a2b561b586a586959165719470b390a39873b473b1736173a86394a254a2a5927192b052a0526451504121903120))).map Grid.toRows)
private def box30664_12_gram10_run32 : Option (Grid 12) := box30664_12_gram10_run32Rows.map Grid.ofRows
private theorem box30664_12_gram10_run32_eq : (box30664_12_gram10_run0.bind (run row30664Orientation.signs 32 0x97419731719091703170713094ba319773b67386b476869571a47094a7b370b3a1939873b4736473907398537062b052905260524391409164515041973131b0b190532094ba54ba53b863b740b7319773b632b67386b876b47686a586959165719470b39873b473b1736173b0739073b863a86394a27062b05260526451504131b043ba63b764974297409773b67386b47686a58695719470b390a39873b473b1736173a86394a254a2a592b052a05264515041312043ba32a963b7649742972197409773b67386b476a2b561b586a586959165719470b390a39873b473b1736173a86394a254a2a5927192b052a0526451504121903120)) = box30664_12_gram10_run32 := by decide +kernel

private def box30664_12_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram10_run32.bind (run row30664Orientation.signs 32 0x97419731719091703170713094ba319773b67386b476869571a47094a7b370b3a1939873b4736473907398537062b052905260524391409164515041973131b0b190532094ba54ba53b863b740b7319773b632b67386b876b47686a586959165719470b39873b473b1736173b0739073b863a86394a27062b05260526451504131b043ba63b764974297409773b67386b47686a58695719470b390a39873b473b1736173a86394a254a2a592b052a05264515041312043ba))).map Grid.toRows)
private def box30664_12_gram10_run64 : Option (Grid 12) := box30664_12_gram10_run64Rows.map Grid.ofRows
private theorem box30664_12_gram10_run64_eq : (box30664_12_gram10_run32.bind (run row30664Orientation.signs 32 0x97419731719091703170713094ba319773b67386b476869571a47094a7b370b3a1939873b4736473907398537062b052905260524391409164515041973131b0b190532094ba54ba53b863b740b7319773b632b67386b876b47686a586959165719470b39873b473b1736173b0739073b863a86394a27062b05260526451504131b043ba63b764974297409773b67386b47686a58695719470b390a39873b473b1736173a86394a254a2a592b052a05264515041312043ba)) = box30664_12_gram10_run64 := by decide +kernel

private def box30664_12_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram10_run64.bind (run row30664Orientation.signs 32 0x97419731719091703170713094ba319773b67386b476869571a47094a7b370b3a1939873b4736473907398537062b052905260524391409164515041973131b0b190532094ba54ba53b863b740b7319773b632b67386b876b47686a586959165719470b39873b473b1736173b0739073b863a86394a27062))).map Grid.toRows)
private def box30664_12_gram10_run96 : Option (Grid 12) := box30664_12_gram10_run96Rows.map Grid.ofRows
private theorem box30664_12_gram10_run96_eq : (box30664_12_gram10_run64.bind (run row30664Orientation.signs 32 0x97419731719091703170713094ba319773b67386b476869571a47094a7b370b3a1939873b4736473907398537062b052905260524391409164515041973131b0b190532094ba54ba53b863b740b7319773b632b67386b876b47686a586959165719470b39873b473b1736173b0739073b863a86394a27062)) = box30664_12_gram10_run96 := by decide +kernel

private def box30664_12_gram10_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram10_run96.bind (run row30664Orientation.signs 28 0x97419731719091703170713094ba319773b67386b476869571a47094a7b370b3a1939873b4736473907398537062b0529052605243914091))).map Grid.toRows)
private def box30664_12_gram10_run128 : Option (Grid 12) := box30664_12_gram10_run128Rows.map Grid.ofRows
private theorem box30664_12_gram10_run128_eq : (box30664_12_gram10_run96.bind (run row30664Orientation.signs 28 0x97419731719091703170713094ba319773b67386b476869571a47094a7b370b3a1939873b4736473907398537062b0529052605243914091)) = box30664_12_gram10_run128 := by decide +kernel

private theorem box30664_12_gram10_run : box30664_12_gram9_left.bind (run row30664Orientation.signs 156 0x97419731719091703170713094ba319773b67386b476869571a47094a7b370b3a1939873b4736473907398537062b052905260524391409164515041973131b0b190532094ba54ba53b863b740b7319773b632b67386b876b47686a586959165719470b39873b473b1736173b0739073b863a86394a27062b05260526451504131b043ba63b764974297409773b67386b47686a58695719470b390a39873b473b1736173a86394a254a2a592b052a05264515041312043ba32a963b7649742972197409773b67386b476a2b561b586a586959165719470b390a39873b473b1736173a86394a254a2a5927192b052a052645150412190312032a963b7b4a7439761972197409773b67386a2b586a5916571a4a7b39073a86354a2a792a592709263b764974297619797b673b692b652b673869876b276a165) = box30664_12_gram10_run128 :=
  run_from_eq row30664Orientation.signs 32 124 0x97419731719091703170713094ba319773b67386b476869571a47094a7b370b3a1939873b4736473907398537062b052905260524391409164515041973131b0b190532094ba54ba53b863b740b7319773b632b67386b876b47686a586959165719470b39873b473b1736173b0739073b863a86394a27062b05260526451504131b043ba63b764974297409773b67386b47686a58695719470b390a39873b473b1736173a86394a254a2a592b052a05264515041312043ba32a963b7649742972197409773b67386b476a2b561b586a586959165719470b390a39873b473b1736173a86394a254a2a5927192b052a052645150412190312032a963b7b4a7439761972197409773b67386a2b586a5916571a4a7b39073a86354a2a792a592709263b764974297619797b673b692b652b673869876b276a165 box30664_12_gram10_run0_eq (run_from_eq row30664Orientation.signs 32 92 0x97419731719091703170713094ba319773b67386b476869571a47094a7b370b3a1939873b4736473907398537062b052905260524391409164515041973131b0b190532094ba54ba53b863b740b7319773b632b67386b876b47686a586959165719470b39873b473b1736173b0739073b863a86394a27062b05260526451504131b043ba63b764974297409773b67386b47686a58695719470b390a39873b473b1736173a86394a254a2a592b052a05264515041312043ba32a963b7649742972197409773b67386b476a2b561b586a586959165719470b390a39873b473b1736173a86394a254a2a5927192b052a0526451504121903120 box30664_12_gram10_run32_eq (run_from_eq row30664Orientation.signs 32 60 0x97419731719091703170713094ba319773b67386b476869571a47094a7b370b3a1939873b4736473907398537062b052905260524391409164515041973131b0b190532094ba54ba53b863b740b7319773b632b67386b876b47686a586959165719470b39873b473b1736173b0739073b863a86394a27062b05260526451504131b043ba63b764974297409773b67386b47686a58695719470b390a39873b473b1736173a86394a254a2a592b052a05264515041312043ba box30664_12_gram10_run64_eq (run_from_eq row30664Orientation.signs 32 28 0x97419731719091703170713094ba319773b67386b476869571a47094a7b370b3a1939873b4736473907398537062b052905260524391409164515041973131b0b190532094ba54ba53b863b740b7319773b632b67386b876b47686a586959165719470b39873b473b1736173b0739073b863a86394a27062 box30664_12_gram10_run96_eq (box30664_12_gram10_run128_eq))))

def box30664_12_gram10 : Tree 12 := .close 156 0x97419731719091703170713094ba319773b67386b476869571a47094a7b370b3a1939873b4736473907398537062b052905260524391409164515041973131b0b190532094ba54ba53b863b740b7319773b632b67386b876b47686a586959165719470b39873b473b1736173b0739073b863a86394a27062b05260526451504131b043ba63b764974297409773b67386b47686a58695719470b390a39873b473b1736173a86394a254a2a592b052a05264515041312043ba32a963b7649742972197409773b67386b476a2b561b586a586959165719470b390a39873b473b1736173a86394a254a2a5927192b052a052645150412190312032a963b7b4a7439761972197409773b67386a2b586a5916571a4a7b39073a86354a2a792a592709263b764974297619797b673b692b652b673869876b276a165
private theorem box30664_12_gram10_checked : box30664_12_gram10.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box30664_12_gram10_run (by decide +kernel)

private def box30664_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram9_right.bind (run row30664Orientation.signs 32 0x63b7b38773b67386b8a586a5a6b376b3a5938673a86353baa6b853b863b773b67386b876b37686a5a5938673a86353b863b773b67386b87686a58673b863a863a59263b773b67386a2b586a586959873a863a592987263b797b673b692b652b67386b2768276))).map Grid.toRows)
private def box30664_12_gram11_run0 : Option (Grid 12) := box30664_12_gram11_run0Rows.map Grid.ofRows
private theorem box30664_12_gram11_run0_eq : (box30664_12_gram9_right.bind (run row30664Orientation.signs 32 0x63b7b38773b67386b8a586a5a6b376b3a5938673a86353baa6b853b863b773b67386b876b37686a5a5938673a86353b863b773b67386b87686a58673b863a863a59263b773b67386a2b586a586959873a863a592987263b797b673b692b652b67386b2768276)) = box30664_12_gram11_run0 := by decide +kernel

private def box30664_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram11_run0.bind (run row30664Orientation.signs 19 0x63b7b38773b67386b8a586a5a6b376b3a5938673a86353baa6b853b863b773b67386b876b376))).map Grid.toRows)
private def box30664_12_gram11_run32 : Option (Grid 12) := box30664_12_gram11_run32Rows.map Grid.ofRows
private theorem box30664_12_gram11_run32_eq : (box30664_12_gram11_run0.bind (run row30664Orientation.signs 19 0x63b7b38773b67386b8a586a5a6b376b3a5938673a86353baa6b853b863b773b67386b876b376)) = box30664_12_gram11_run32 := by decide +kernel

private theorem box30664_12_gram11_run : box30664_12_gram9_right.bind (run row30664Orientation.signs 51 0x63b7b38773b67386b8a586a5a6b376b3a5938673a86353baa6b853b863b773b67386b876b37686a5a5938673a86353b863b773b67386b87686a58673b863a863a59263b773b67386a2b586a586959873a863a592987263b797b673b692b652b67386b2768276) = box30664_12_gram11_run32 :=
  run_from_eq row30664Orientation.signs 32 19 0x63b7b38773b67386b8a586a5a6b376b3a5938673a86353baa6b853b863b773b67386b876b37686a5a5938673a86353b863b773b67386b87686a58673b863a863a59263b773b67386a2b586a586959873a863a592987263b797b673b692b652b67386b2768276 box30664_12_gram11_run0_eq (box30664_12_gram11_run32_eq)

def box30664_12_gram11 : Tree 12 := .close 51 0x63b7b38773b67386b8a586a5a6b376b3a5938673a86353baa6b853b863b773b67386b876b37686a5a5938673a86353b863b773b67386b87686a58673b863a863a59263b773b67386a2b586a586959873a863a592987263b797b673b692b652b67386b2768276
private theorem box30664_12_gram11_checked : box30664_12_gram11.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box30664_12_gram11_run (by decide +kernel)

def box30664_12_gram9 : Tree 12 := .split 33 0xa2b586a590a3a863a59263a96197a6b5a2b586a5a0b3a863a592b152b052a05263a9a6b5a2b586a57194a8635092a6b9a5b963b9b3a997b653b692b652b6b596b195 6 7 (80451446055555) box30664_12_gram10 box30664_12_gram11
private theorem box30664_12_gram9_checked : box30664_12_gram9.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram9_run box30664_12_gram9_left_eq box30664_12_gram9_right_eq box30664_12_gram10_checked box30664_12_gram11_checked

private def box30664_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram8_right.bind (run row30664Orientation.signs 32 0x61b570b3b152b0525041219040977386b8a586a5869570b39873b1739073a863b152b05250414097738686a5869570b39873a863b0525041409773b67386a2b586a5869570b398739073a863a592b0525041312063a92197409773b632b67386a6b5a2b586a59073a863a592549263a94297619773b6738698b5a6b5a2b586a57194a86370926092987294baa6b9a5b963b9b3a9b49797b692b652b6b596))).map Grid.toRows)
private def box30664_12_gram12_run0 : Option (Grid 12) := box30664_12_gram12_run0Rows.map Grid.ofRows
private theorem box30664_12_gram12_run0_eq : (box30664_12_gram8_right.bind (run row30664Orientation.signs 32 0x61b570b3b152b0525041219040977386b8a586a5869570b39873b1739073a863b152b05250414097738686a5869570b39873a863b0525041409773b67386a2b586a5869570b398739073a863a592b0525041312063a92197409773b632b67386a6b5a2b586a59073a863a592549263a94297619773b6738698b5a6b5a2b586a57194a86370926092987294baa6b9a5b963b9b3a9b49797b692b652b6b596)) = box30664_12_gram12_run0 := by decide +kernel

private def box30664_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram12_run0.bind (run row30664Orientation.signs 32 0x61b570b3b152b0525041219040977386b8a586a5869570b39873b1739073a863b152b05250414097738686a5869570b39873a863b0525041409773b67386a2b586a5869570b398739073a863a592b0525041312063a92197409773b632b6))).map Grid.toRows)
private def box30664_12_gram12_run32 : Option (Grid 12) := box30664_12_gram12_run32Rows.map Grid.ofRows
private theorem box30664_12_gram12_run32_eq : (box30664_12_gram12_run0.bind (run row30664Orientation.signs 32 0x61b570b3b152b0525041219040977386b8a586a5869570b39873b1739073a863b152b05250414097738686a5869570b39873a863b0525041409773b67386a2b586a5869570b398739073a863a592b0525041312063a92197409773b632b6)) = box30664_12_gram12_run32 := by decide +kernel

private def box30664_12_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram12_run32.bind (run row30664Orientation.signs 15 0x61b570b3b152b0525041219040977386b8a586a5869570b39873b1739073))).map Grid.toRows)
private def box30664_12_gram12_run64 : Option (Grid 12) := box30664_12_gram12_run64Rows.map Grid.ofRows
private theorem box30664_12_gram12_run64_eq : (box30664_12_gram12_run32.bind (run row30664Orientation.signs 15 0x61b570b3b152b0525041219040977386b8a586a5869570b39873b1739073)) = box30664_12_gram12_run64 := by decide +kernel

private theorem box30664_12_gram12_run : box30664_12_gram8_right.bind (run row30664Orientation.signs 79 0x61b570b3b152b0525041219040977386b8a586a5869570b39873b1739073a863b152b05250414097738686a5869570b39873a863b0525041409773b67386a2b586a5869570b398739073a863a592b0525041312063a92197409773b632b67386a6b5a2b586a59073a863a592549263a94297619773b6738698b5a6b5a2b586a57194a86370926092987294baa6b9a5b963b9b3a9b49797b692b652b6b596) = box30664_12_gram12_run64 :=
  run_from_eq row30664Orientation.signs 32 47 0x61b570b3b152b0525041219040977386b8a586a5869570b39873b1739073a863b152b05250414097738686a5869570b39873a863b0525041409773b67386a2b586a5869570b398739073a863a592b0525041312063a92197409773b632b67386a6b5a2b586a59073a863a592549263a94297619773b6738698b5a6b5a2b586a57194a86370926092987294baa6b9a5b963b9b3a9b49797b692b652b6b596 box30664_12_gram12_run0_eq (run_from_eq row30664Orientation.signs 32 15 0x61b570b3b152b0525041219040977386b8a586a5869570b39873b1739073a863b152b05250414097738686a5869570b39873a863b0525041409773b67386a2b586a5869570b398739073a863a592b0525041312063a92197409773b632b6 box30664_12_gram12_run32_eq (box30664_12_gram12_run64_eq))

private def box30664_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram12_run64 0 0 6 7 (80451446055555) false).map Grid.toRows)
private def box30664_12_gram12_left : Option (Grid 12) := box30664_12_gram12_leftRows.map Grid.ofRows
private theorem box30664_12_gram12_left_eq : splitChild? row30664Orientation.signs box30664_12_gram12_run64 0 0 6 7 (80451446055555) false = box30664_12_gram12_left := by decide +kernel

private def box30664_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram12_run64 0 0 6 7 (80451446055555) true).map Grid.toRows)
private def box30664_12_gram12_right : Option (Grid 12) := box30664_12_gram12_rightRows.map Grid.ofRows
private theorem box30664_12_gram12_right_eq : splitChild? row30664Orientation.signs box30664_12_gram12_run64 0 0 6 7 (80451446055555) true = box30664_12_gram12_right := by decide +kernel

private def box30664_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram12_left.bind (run row30664Orientation.signs 32 0x9742425197312130312094ba54ba42b732b73197b487218773b67386b876847681b5b8a586a586958295817571a4a7939873a86384a2a5927192b152a152219063b782b7b4a7219773b675967386b476a2b5b8a586a586958295916571a4a79398739073a863a5927092a152219063b7649742976197219797b673b692b652b67386b276916590737062))).map Grid.toRows)
private def box30664_12_gram13_run0 : Option (Grid 12) := box30664_12_gram13_run0Rows.map Grid.ofRows
private theorem box30664_12_gram13_run0_eq : (box30664_12_gram12_left.bind (run row30664Orientation.signs 32 0x9742425197312130312094ba54ba42b732b73197b487218773b67386b876847681b5b8a586a586958295817571a4a7939873a86384a2a5927192b152a152219063b782b7b4a7219773b675967386b476a2b5b8a586a586958295916571a4a79398739073a863a5927092a152219063b7649742976197219797b673b692b652b67386b276916590737062)) = box30664_12_gram13_run0 := by decide +kernel

private def box30664_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram13_run0.bind (run row30664Orientation.signs 32 0x9742425197312130312094ba54ba42b732b73197b487218773b67386b876847681b5b8a586a586958295817571a4a7939873a86384a2a5927192b152a152219063b782b7b4a7219773b6))).map Grid.toRows)
private def box30664_12_gram13_run32 : Option (Grid 12) := box30664_12_gram13_run32Rows.map Grid.ofRows
private theorem box30664_12_gram13_run32_eq : (box30664_12_gram13_run0.bind (run row30664Orientation.signs 32 0x9742425197312130312094ba54ba42b732b73197b487218773b67386b876847681b5b8a586a586958295817571a4a7939873a86384a2a5927192b152a152219063b782b7b4a7219773b6)) = box30664_12_gram13_run32 := by decide +kernel

private def box30664_12_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram13_run32.bind (run row30664Orientation.signs 5 0x97424251973121303120))).map Grid.toRows)
private def box30664_12_gram13_run64 : Option (Grid 12) := box30664_12_gram13_run64Rows.map Grid.ofRows
private theorem box30664_12_gram13_run64_eq : (box30664_12_gram13_run32.bind (run row30664Orientation.signs 5 0x97424251973121303120)) = box30664_12_gram13_run64 := by decide +kernel

private theorem box30664_12_gram13_run : box30664_12_gram12_left.bind (run row30664Orientation.signs 69 0x9742425197312130312094ba54ba42b732b73197b487218773b67386b876847681b5b8a586a586958295817571a4a7939873a86384a2a5927192b152a152219063b782b7b4a7219773b675967386b476a2b5b8a586a586958295916571a4a79398739073a863a5927092a152219063b7649742976197219797b673b692b652b67386b276916590737062) = box30664_12_gram13_run64 :=
  run_from_eq row30664Orientation.signs 32 37 0x9742425197312130312094ba54ba42b732b73197b487218773b67386b876847681b5b8a586a586958295817571a4a7939873a86384a2a5927192b152a152219063b782b7b4a7219773b675967386b476a2b5b8a586a586958295916571a4a79398739073a863a5927092a152219063b7649742976197219797b673b692b652b67386b276916590737062 box30664_12_gram13_run0_eq (run_from_eq row30664Orientation.signs 32 5 0x9742425197312130312094ba54ba42b732b73197b487218773b67386b876847681b5b8a586a586958295817571a4a7939873a86384a2a5927192b152a152219063b782b7b4a7219773b6 box30664_12_gram13_run32_eq (box30664_12_gram13_run64_eq))

def box30664_12_gram13 : Tree 12 := .close 69 0x9742425197312130312094ba54ba42b732b73197b487218773b67386b876847681b5b8a586a586958295817571a4a7939873a86384a2a5927192b152a152219063b782b7b4a7219773b675967386b476a2b5b8a586a586958295916571a4a79398739073a863a5927092a152219063b7649742976197219797b673b692b652b67386b276916590737062
private theorem box30664_12_gram13_checked : box30664_12_gram13.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box30664_12_gram13_run (by decide +kernel)

private def box30664_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram12_right.bind (run row30664Orientation.signs 9 0x63b7b38773b67386b8a5a86386b763b7b876))).map Grid.toRows)
private def box30664_12_gram14_run0 : Option (Grid 12) := box30664_12_gram14_run0Rows.map Grid.ofRows
private theorem box30664_12_gram14_run0_eq : (box30664_12_gram12_right.bind (run row30664Orientation.signs 9 0x63b7b38773b67386b8a5a86386b763b7b876)) = box30664_12_gram14_run0 := by decide +kernel

private theorem box30664_12_gram14_run : box30664_12_gram12_right.bind (run row30664Orientation.signs 9 0x63b7b38773b67386b8a5a86386b763b7b876) = box30664_12_gram14_run0 :=
  box30664_12_gram14_run0_eq

def box30664_12_gram14 : Tree 12 := .close 9 0x63b7b38773b67386b8a5a86386b763b7b876
private theorem box30664_12_gram14_checked : box30664_12_gram14.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box30664_12_gram14_run (by decide +kernel)

def box30664_12_gram12 : Tree 12 := .split 79 0x61b570b3b152b0525041219040977386b8a586a5869570b39873b1739073a863b152b05250414097738686a5869570b39873a863b0525041409773b67386a2b586a5869570b398739073a863a592b0525041312063a92197409773b632b67386a6b5a2b586a59073a863a592549263a94297619773b6738698b5a6b5a2b586a57194a86370926092987294baa6b9a5b963b9b3a9b49797b692b652b6b596 6 7 (80451446055555) box30664_12_gram13 box30664_12_gram14
private theorem box30664_12_gram12_checked : box30664_12_gram12.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box30664_12_gram12_run box30664_12_gram12_left_eq box30664_12_gram12_right_eq box30664_12_gram13_checked box30664_12_gram14_checked

def box30664_12_gram8 : Tree 12 := .split 4 0x82a5a2b652b6b276 9 11 (-199853369881415) box30664_12_gram9 box30664_12_gram12
private theorem box30664_12_gram8_checked : box30664_12_gram8.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram8_run box30664_12_gram8_left_eq box30664_12_gram8_right_eq box30664_12_gram9_checked box30664_12_gram12_checked

private def box30664_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram7_right.bind (run row30664Orientation.signs 3 0xa2b552b6b276))).map Grid.toRows)
private def box30664_12_gram15_run0 : Option (Grid 12) := box30664_12_gram15_run0Rows.map Grid.ofRows
private theorem box30664_12_gram15_run0_eq : (box30664_12_gram7_right.bind (run row30664Orientation.signs 3 0xa2b552b6b276)) = box30664_12_gram15_run0 := by decide +kernel

private theorem box30664_12_gram15_run : box30664_12_gram7_right.bind (run row30664Orientation.signs 3 0xa2b552b6b276) = box30664_12_gram15_run0 :=
  box30664_12_gram15_run0_eq

private def box30664_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram15_run0 0 0 9 11 (-199853369881415) false).map Grid.toRows)
private def box30664_12_gram15_left : Option (Grid 12) := box30664_12_gram15_leftRows.map Grid.ofRows
private theorem box30664_12_gram15_left_eq : splitChild? row30664Orientation.signs box30664_12_gram15_run0 0 0 9 11 (-199853369881415) false = box30664_12_gram15_left := by decide +kernel

private def box30664_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram15_run0 0 0 9 11 (-199853369881415) true).map Grid.toRows)
private def box30664_12_gram15_right : Option (Grid 12) := box30664_12_gram15_rightRows.map Grid.ofRows
private theorem box30664_12_gram15_right_eq : splitChild? row30664Orientation.signs box30664_12_gram15_run0 0 0 9 11 (-199853369881415) true = box30664_12_gram15_right := by decide +kernel

private def box30664_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram15_left.bind (run row30664Orientation.signs 32 0x63b773b6738686a586959873a86363b773b6738663b773b6738686a5a86363b773b6738686a5a86363b773b6738686a5a86363a953b69876a6b586a5a863a6b9a5b963b9b3a997b6b596))).map Grid.toRows)
private def box30664_12_gram16_run0 : Option (Grid 12) := box30664_12_gram16_run0Rows.map Grid.ofRows
private theorem box30664_12_gram16_run0_eq : (box30664_12_gram15_left.bind (run row30664Orientation.signs 32 0x63b773b6738686a586959873a86363b773b6738663b773b6738686a5a86363b773b6738686a5a86363b773b6738686a5a86363a953b69876a6b586a5a863a6b9a5b963b9b3a997b6b596)) = box30664_12_gram16_run0 := by decide +kernel

private def box30664_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram16_run0.bind (run row30664Orientation.signs 5 0x63b773b6738686a58695))).map Grid.toRows)
private def box30664_12_gram16_run32 : Option (Grid 12) := box30664_12_gram16_run32Rows.map Grid.ofRows
private theorem box30664_12_gram16_run32_eq : (box30664_12_gram16_run0.bind (run row30664Orientation.signs 5 0x63b773b6738686a58695)) = box30664_12_gram16_run32 := by decide +kernel

private theorem box30664_12_gram16_run : box30664_12_gram15_left.bind (run row30664Orientation.signs 37 0x63b773b6738686a586959873a86363b773b6738663b773b6738686a5a86363b773b6738686a5a86363b773b6738686a5a86363a953b69876a6b586a5a863a6b9a5b963b9b3a997b6b596) = box30664_12_gram16_run32 :=
  run_from_eq row30664Orientation.signs 32 5 0x63b773b6738686a586959873a86363b773b6738663b773b6738686a5a86363b773b6738686a5a86363b773b6738686a5a86363a953b69876a6b586a5a863a6b9a5b963b9b3a997b6b596 box30664_12_gram16_run0_eq (box30664_12_gram16_run32_eq)

private def box30664_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram16_run32 0 0 6 7 (91690351411545) false).map Grid.toRows)
private def box30664_12_gram16_left : Option (Grid 12) := box30664_12_gram16_leftRows.map Grid.ofRows
private theorem box30664_12_gram16_left_eq : splitChild? row30664Orientation.signs box30664_12_gram16_run32 0 0 6 7 (91690351411545) false = box30664_12_gram16_left := by decide +kernel

private def box30664_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram16_run32 0 0 6 7 (91690351411545) true).map Grid.toRows)
private def box30664_12_gram16_right : Option (Grid 12) := box30664_12_gram16_rightRows.map Grid.ofRows
private theorem box30664_12_gram16_right_eq : splitChild? row30664Orientation.signs box30664_12_gram16_run32 0 0 6 7 (91690351411545) true = box30664_12_gram16_right := by decide +kernel

private def box30664_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram16_left.bind (run row30664Orientation.signs 32 0x738686a5a6b376b3a5938673a863a6b886b763b7538773b675967386b876b376b8a586a5a5938673a86353b863b797b673b67386b87686a586959873b863a863))).map Grid.toRows)
private def box30664_12_gram17_run0 : Option (Grid 12) := box30664_12_gram17_run0Rows.map Grid.ofRows
private theorem box30664_12_gram17_run0_eq : (box30664_12_gram16_left.bind (run row30664Orientation.signs 32 0x738686a5a6b376b3a5938673a863a6b886b763b7538773b675967386b876b376b8a586a5a5938673a86353b863b797b673b67386b87686a586959873b863a863)) = box30664_12_gram17_run0 := by decide +kernel

private theorem box30664_12_gram17_run : box30664_12_gram16_left.bind (run row30664Orientation.signs 32 0x738686a5a6b376b3a5938673a863a6b886b763b7538773b675967386b876b376b8a586a5a5938673a86353b863b797b673b67386b87686a586959873b863a863) = box30664_12_gram17_run0 :=
  box30664_12_gram17_run0_eq

def box30664_12_gram17 : Tree 12 := .close 32 0x738686a5a6b376b3a5938673a863a6b886b763b7538773b675967386b876b376b8a586a5a5938673a86353b863b797b673b67386b87686a586959873b863a863
private theorem box30664_12_gram17_checked : box30664_12_gram17.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box30664_12_gram17_run (by decide +kernel)

private def box30664_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram16_right.bind (run row30664Orientation.signs 13 0xb38773b67386b876b376b8a586a5a593a86363b7538775b673b6))).map Grid.toRows)
private def box30664_12_gram18_run0 : Option (Grid 12) := box30664_12_gram18_run0Rows.map Grid.ofRows
private theorem box30664_12_gram18_run0_eq : (box30664_12_gram16_right.bind (run row30664Orientation.signs 13 0xb38773b67386b876b376b8a586a5a593a86363b7538775b673b6)) = box30664_12_gram18_run0 := by decide +kernel

private theorem box30664_12_gram18_run : box30664_12_gram16_right.bind (run row30664Orientation.signs 13 0xb38773b67386b876b376b8a586a5a593a86363b7538775b673b6) = box30664_12_gram18_run0 :=
  box30664_12_gram18_run0_eq

def box30664_12_gram18 : Tree 12 := .close 13 0xb38773b67386b876b376b8a586a5a593a86363b7538775b673b6
private theorem box30664_12_gram18_checked : box30664_12_gram18.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box30664_12_gram18_run (by decide +kernel)

def box30664_12_gram16 : Tree 12 := .split 37 0x63b773b6738686a586959873a86363b773b6738663b773b6738686a5a86363b773b6738686a5a86363b773b6738686a5a86363a953b69876a6b586a5a863a6b9a5b963b9b3a997b6b596 6 7 (91690351411545) box30664_12_gram17 box30664_12_gram18
private theorem box30664_12_gram16_checked : box30664_12_gram16.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram16_run box30664_12_gram16_left_eq box30664_12_gram16_right_eq box30664_12_gram17_checked box30664_12_gram18_checked

private def box30664_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram15_right.bind (run row30664Orientation.signs 32 0xb8767683b86386b763b773b67386b876b8a586a5869576b39873a86363b7738686a586959873a86363b773b6738686a5a86363a986a5a8639872a6b9a5b963b9b3a997b6b59682a5))).map Grid.toRows)
private def box30664_12_gram19_run0 : Option (Grid 12) := box30664_12_gram19_run0Rows.map Grid.ofRows
private theorem box30664_12_gram19_run0_eq : (box30664_12_gram15_right.bind (run row30664Orientation.signs 32 0xb8767683b86386b763b773b67386b876b8a586a5869576b39873a86363b7738686a586959873a86363b773b6738686a5a86363a986a5a8639872a6b9a5b963b9b3a997b6b59682a5)) = box30664_12_gram19_run0 := by decide +kernel

private def box30664_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram19_run0.bind (run row30664Orientation.signs 4 0xb8767683b86386b7))).map Grid.toRows)
private def box30664_12_gram19_run32 : Option (Grid 12) := box30664_12_gram19_run32Rows.map Grid.ofRows
private theorem box30664_12_gram19_run32_eq : (box30664_12_gram19_run0.bind (run row30664Orientation.signs 4 0xb8767683b86386b7)) = box30664_12_gram19_run32 := by decide +kernel

private theorem box30664_12_gram19_run : box30664_12_gram15_right.bind (run row30664Orientation.signs 36 0xb8767683b86386b763b773b67386b876b8a586a5869576b39873a86363b7738686a586959873a86363b773b6738686a5a86363a986a5a8639872a6b9a5b963b9b3a997b6b59682a5) = box30664_12_gram19_run32 :=
  run_from_eq row30664Orientation.signs 32 4 0xb8767683b86386b763b773b67386b876b8a586a5869576b39873a86363b7738686a586959873a86363b773b6738686a5a86363a986a5a8639872a6b9a5b963b9b3a997b6b59682a5 box30664_12_gram19_run0_eq (box30664_12_gram19_run32_eq)

def box30664_12_gram19 : Tree 12 := .close 36 0xb8767683b86386b763b773b67386b876b8a586a5869576b39873a86363b7738686a586959873a86363b773b6738686a5a86363a986a5a8639872a6b9a5b963b9b3a997b6b59682a5
private theorem box30664_12_gram19_checked : box30664_12_gram19.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box30664_12_gram19_run (by decide +kernel)

def box30664_12_gram15 : Tree 12 := .split 3 0xa2b552b6b276 9 11 (-199853369881415) box30664_12_gram16 box30664_12_gram19
private theorem box30664_12_gram15_checked : box30664_12_gram15.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box30664_12_gram15_run box30664_12_gram15_left_eq box30664_12_gram15_right_eq box30664_12_gram16_checked box30664_12_gram19_checked

def box30664_12_gram7 : Tree 12 := .split 2 0xb3a9b596 6 7 (86070898733550) box30664_12_gram8 box30664_12_gram15
private theorem box30664_12_gram7_checked : box30664_12_gram7.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram7_run box30664_12_gram7_left_eq box30664_12_gram7_right_eq box30664_12_gram8_checked box30664_12_gram15_checked

private def box30664_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram6_right.bind (run row30664Orientation.signs 2 0x98b6b596))).map Grid.toRows)
private def box30664_12_gram20_run0 : Option (Grid 12) := box30664_12_gram20_run0Rows.map Grid.ofRows
private theorem box30664_12_gram20_run0_eq : (box30664_12_gram6_right.bind (run row30664Orientation.signs 2 0x98b6b596)) = box30664_12_gram20_run0 := by decide +kernel

private theorem box30664_12_gram20_run : box30664_12_gram6_right.bind (run row30664Orientation.signs 2 0x98b6b596) = box30664_12_gram20_run0 :=
  box30664_12_gram20_run0_eq

private def box30664_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram20_run0 0 0 6 7 (86070898733550) false).map Grid.toRows)
private def box30664_12_gram20_left : Option (Grid 12) := box30664_12_gram20_leftRows.map Grid.ofRows
private theorem box30664_12_gram20_left_eq : splitChild? row30664Orientation.signs box30664_12_gram20_run0 0 0 6 7 (86070898733550) false = box30664_12_gram20_left := by decide +kernel

private def box30664_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram20_run0 0 0 6 7 (86070898733550) true).map Grid.toRows)
private def box30664_12_gram20_right : Option (Grid 12) := box30664_12_gram20_rightRows.map Grid.ofRows
private theorem box30664_12_gram20_right_eq : splitChild? row30664Orientation.signs box30664_12_gram20_run0 0 0 6 7 (86070898733550) true = box30664_12_gram20_right := by decide +kernel

private def box30664_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram20_left.bind (run row30664Orientation.signs 3 0x73b663a9a6b5))).map Grid.toRows)
private def box30664_12_gram21_run0 : Option (Grid 12) := box30664_12_gram21_run0Rows.map Grid.ofRows
private theorem box30664_12_gram21_run0_eq : (box30664_12_gram20_left.bind (run row30664Orientation.signs 3 0x73b663a9a6b5)) = box30664_12_gram21_run0 := by decide +kernel

private theorem box30664_12_gram21_run : box30664_12_gram20_left.bind (run row30664Orientation.signs 3 0x73b663a9a6b5) = box30664_12_gram21_run0 :=
  box30664_12_gram21_run0_eq

private def box30664_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram21_run0 0 0 9 11 (-180162394345365) false).map Grid.toRows)
private def box30664_12_gram21_left : Option (Grid 12) := box30664_12_gram21_leftRows.map Grid.ofRows
private theorem box30664_12_gram21_left_eq : splitChild? row30664Orientation.signs box30664_12_gram21_run0 0 0 9 11 (-180162394345365) false = box30664_12_gram21_left := by decide +kernel

private def box30664_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram21_run0 0 0 9 11 (-180162394345365) true).map Grid.toRows)
private def box30664_12_gram21_right : Option (Grid 12) := box30664_12_gram21_rightRows.map Grid.ofRows
private theorem box30664_12_gram21_right_eq : splitChild? row30664Orientation.signs box30664_12_gram21_run0 0 0 9 11 (-180162394345365) true = box30664_12_gram21_right := by decide +kernel

private def box30664_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram21_left.bind (run row30664Orientation.signs 28 0x63b7b38773b67386b8a576b3a86386b773b67386b876b8a586a586959873a86363a973b6738698b5a6b586a5a863a6b9a5b9b3a997b6b596))).map Grid.toRows)
private def box30664_12_gram22_run0 : Option (Grid 12) := box30664_12_gram22_run0Rows.map Grid.ofRows
private theorem box30664_12_gram22_run0_eq : (box30664_12_gram21_left.bind (run row30664Orientation.signs 28 0x63b7b38773b67386b8a576b3a86386b773b67386b876b8a586a586959873a86363a973b6738698b5a6b586a5a863a6b9a5b9b3a997b6b596)) = box30664_12_gram22_run0 := by decide +kernel

private theorem box30664_12_gram22_run : box30664_12_gram21_left.bind (run row30664Orientation.signs 28 0x63b7b38773b67386b8a576b3a86386b773b67386b876b8a586a586959873a86363a973b6738698b5a6b586a5a863a6b9a5b9b3a997b6b596) = box30664_12_gram22_run0 :=
  box30664_12_gram22_run0_eq

def box30664_12_gram22 : Tree 12 := .close 28 0x63b7b38773b67386b8a576b3a86386b773b67386b876b8a586a586959873a86363a973b6738698b5a6b586a5a863a6b9a5b9b3a997b6b596
private theorem box30664_12_gram22_checked : box30664_12_gram22.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box30664_12_gram22_run (by decide +kernel)

private def box30664_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram21_right.bind (run row30664Orientation.signs 19 0x63b7b38773b67386b876b8a586a58673a86363a973b6738686a5a863a6b9a5b963b9b3a9b596))).map Grid.toRows)
private def box30664_12_gram23_run0 : Option (Grid 12) := box30664_12_gram23_run0Rows.map Grid.ofRows
private theorem box30664_12_gram23_run0_eq : (box30664_12_gram21_right.bind (run row30664Orientation.signs 19 0x63b7b38773b67386b876b8a586a58673a86363a973b6738686a5a863a6b9a5b963b9b3a9b596)) = box30664_12_gram23_run0 := by decide +kernel

private theorem box30664_12_gram23_run : box30664_12_gram21_right.bind (run row30664Orientation.signs 19 0x63b7b38773b67386b876b8a586a58673a86363a973b6738686a5a863a6b9a5b963b9b3a9b596) = box30664_12_gram23_run0 :=
  box30664_12_gram23_run0_eq

def box30664_12_gram23 : Tree 12 := .close 19 0x63b7b38773b67386b876b8a586a58673a86363a973b6738686a5a863a6b9a5b963b9b3a9b596
private theorem box30664_12_gram23_checked : box30664_12_gram23.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box30664_12_gram23_run (by decide +kernel)

def box30664_12_gram21 : Tree 12 := .split 3 0x73b663a9a6b5 9 11 (-180162394345365) box30664_12_gram22 box30664_12_gram23
private theorem box30664_12_gram21_checked : box30664_12_gram21.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram21_run box30664_12_gram21_left_eq box30664_12_gram21_right_eq box30664_12_gram22_checked box30664_12_gram23_checked

private def box30664_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram20_right.bind (run row30664Orientation.signs 1 0x73b6))).map Grid.toRows)
private def box30664_12_gram24_run0 : Option (Grid 12) := box30664_12_gram24_run0Rows.map Grid.ofRows
private theorem box30664_12_gram24_run0_eq : (box30664_12_gram20_right.bind (run row30664Orientation.signs 1 0x73b6)) = box30664_12_gram24_run0 := by decide +kernel

private theorem box30664_12_gram24_run : box30664_12_gram20_right.bind (run row30664Orientation.signs 1 0x73b6) = box30664_12_gram24_run0 :=
  box30664_12_gram24_run0_eq

private def box30664_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram24_run0 0 0 9 11 (-180162394345365) false).map Grid.toRows)
private def box30664_12_gram24_left : Option (Grid 12) := box30664_12_gram24_leftRows.map Grid.ofRows
private theorem box30664_12_gram24_left_eq : splitChild? row30664Orientation.signs box30664_12_gram24_run0 0 0 9 11 (-180162394345365) false = box30664_12_gram24_left := by decide +kernel

private def box30664_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram24_run0 0 0 9 11 (-180162394345365) true).map Grid.toRows)
private def box30664_12_gram24_right : Option (Grid 12) := box30664_12_gram24_rightRows.map Grid.ofRows
private theorem box30664_12_gram24_right_eq : splitChild? row30664Orientation.signs box30664_12_gram24_run0 0 0 9 11 (-180162394345365) true = box30664_12_gram24_right := by decide +kernel

private def box30664_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram24_left.bind (run row30664Orientation.signs 21 0x93bab38773b67386b876b8a586a586959873a86363a973b6738686a5a863a6b9a5b963b9b3a997b6b596))).map Grid.toRows)
private def box30664_12_gram25_run0 : Option (Grid 12) := box30664_12_gram25_run0Rows.map Grid.ofRows
private theorem box30664_12_gram25_run0_eq : (box30664_12_gram24_left.bind (run row30664Orientation.signs 21 0x93bab38773b67386b876b8a586a586959873a86363a973b6738686a5a863a6b9a5b963b9b3a997b6b596)) = box30664_12_gram25_run0 := by decide +kernel

private theorem box30664_12_gram25_run : box30664_12_gram24_left.bind (run row30664Orientation.signs 21 0x93bab38773b67386b876b8a586a586959873a86363a973b6738686a5a863a6b9a5b963b9b3a997b6b596) = box30664_12_gram25_run0 :=
  box30664_12_gram25_run0_eq

def box30664_12_gram25 : Tree 12 := .close 21 0x93bab38773b67386b876b8a586a586959873a86363a973b6738686a5a863a6b9a5b963b9b3a997b6b596
private theorem box30664_12_gram25_checked : box30664_12_gram25.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box30664_12_gram25_run (by decide +kernel)

private def box30664_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram24_right.bind (run row30664Orientation.signs 21 0x93bab38773b67386b876b8a586a586959873a86363a973b6738686a5a863a6b9a5b963b9b3a997b6b596))).map Grid.toRows)
private def box30664_12_gram26_run0 : Option (Grid 12) := box30664_12_gram26_run0Rows.map Grid.ofRows
private theorem box30664_12_gram26_run0_eq : (box30664_12_gram24_right.bind (run row30664Orientation.signs 21 0x93bab38773b67386b876b8a586a586959873a86363a973b6738686a5a863a6b9a5b963b9b3a997b6b596)) = box30664_12_gram26_run0 := by decide +kernel

private theorem box30664_12_gram26_run : box30664_12_gram24_right.bind (run row30664Orientation.signs 21 0x93bab38773b67386b876b8a586a586959873a86363a973b6738686a5a863a6b9a5b963b9b3a997b6b596) = box30664_12_gram26_run0 :=
  box30664_12_gram26_run0_eq

def box30664_12_gram26 : Tree 12 := .close 21 0x93bab38773b67386b876b8a586a586959873a86363a973b6738686a5a863a6b9a5b963b9b3a997b6b596
private theorem box30664_12_gram26_checked : box30664_12_gram26.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box30664_12_gram26_run (by decide +kernel)

def box30664_12_gram24 : Tree 12 := .split 1 0x73b6 9 11 (-180162394345365) box30664_12_gram25 box30664_12_gram26
private theorem box30664_12_gram24_checked : box30664_12_gram24.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box30664_12_gram24_run box30664_12_gram24_left_eq box30664_12_gram24_right_eq box30664_12_gram25_checked box30664_12_gram26_checked

def box30664_12_gram20 : Tree 12 := .split 2 0x98b6b596 6 7 (86070898733550) box30664_12_gram21 box30664_12_gram24
private theorem box30664_12_gram20_checked : box30664_12_gram20.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box30664_12_gram20_run box30664_12_gram20_left_eq box30664_12_gram20_right_eq box30664_12_gram21_checked box30664_12_gram24_checked

def box30664_12_gram6 : Tree 12 := .split 3 0x527675966472 9 11 (-190007882113390) box30664_12_gram7 box30664_12_gram20
theorem box30664_12_gram6_checked : box30664_12_gram6.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box30664_12_gram6_run box30664_12_gram6_left_eq box30664_12_gram6_right_eq box30664_12_gram7_checked box30664_12_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
