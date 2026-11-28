module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.Bounds

/-! # Gram checks for row 23068 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram114_right.bind (run row23068Orientation.signs 3 0x81b561b5b781))).map Grid.toRows)
private def box23068_14_gram134_run0 : Option (Grid 12) := box23068_14_gram134_run0Rows.map Grid.ofRows
private theorem box23068_14_gram134_run0_eq : (box23068_14_gram114_right.bind (run row23068Orientation.signs 3 0x81b561b5b781)) = box23068_14_gram134_run0 := by decide +kernel

private theorem box23068_14_gram134_run : box23068_14_gram114_right.bind (run row23068Orientation.signs 3 0x81b561b5b781) = box23068_14_gram134_run0 :=
  box23068_14_gram134_run0_eq

private def box23068_14_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram134_run0 0 0 0 5 (177104068583975) false).map Grid.toRows)
private def box23068_14_gram134_left : Option (Grid 12) := box23068_14_gram134_leftRows.map Grid.ofRows
private theorem box23068_14_gram134_left_eq : splitChild? row23068Orientation.signs box23068_14_gram134_run0 0 0 0 5 (177104068583975) false = box23068_14_gram134_left := by decide +kernel

private def box23068_14_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram134_run0 0 0 0 5 (177104068583975) true).map Grid.toRows)
private def box23068_14_gram134_right : Option (Grid 12) := box23068_14_gram134_rightRows.map Grid.ofRows
private theorem box23068_14_gram134_right_eq : splitChild? row23068Orientation.signs box23068_14_gram134_run0 0 0 0 5 (177104068583975) true = box23068_14_gram134_right := by decide +kernel

private def box23068_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram134_left.bind (run row23068Orientation.signs 32 0x7132213032107194b7327532b2614351b32191b0b46091607450213032107094605275327032213032107450213032107532703254b1b2614061b25161b0b960b460213032107053b05121505310))).map Grid.toRows)
private def box23068_14_gram135_run0 : Option (Grid 12) := box23068_14_gram135_run0Rows.map Grid.ofRows
private theorem box23068_14_gram135_run0_eq : (box23068_14_gram134_left.bind (run row23068Orientation.signs 32 0x7132213032107194b7327532b2614351b32191b0b46091607450213032107094605275327032213032107450213032107532703254b1b2614061b25161b0b960b460213032107053b05121505310)) = box23068_14_gram135_run0 := by decide +kernel

private def box23068_14_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram135_run0.bind (run row23068Orientation.signs 7 0x7132213032107194b7327532b261))).map Grid.toRows)
private def box23068_14_gram135_run32 : Option (Grid 12) := box23068_14_gram135_run32Rows.map Grid.ofRows
private theorem box23068_14_gram135_run32_eq : (box23068_14_gram135_run0.bind (run row23068Orientation.signs 7 0x7132213032107194b7327532b261)) = box23068_14_gram135_run32 := by decide +kernel

private theorem box23068_14_gram135_run : box23068_14_gram134_left.bind (run row23068Orientation.signs 39 0x7132213032107194b7327532b2614351b32191b0b46091607450213032107094605275327032213032107450213032107532703254b1b2614061b25161b0b960b460213032107053b05121505310) = box23068_14_gram135_run32 :=
  run_from_eq row23068Orientation.signs 32 7 0x7132213032107194b7327532b2614351b32191b0b46091607450213032107094605275327032213032107450213032107532703254b1b2614061b25161b0b960b460213032107053b05121505310 box23068_14_gram135_run0_eq (box23068_14_gram135_run32_eq)

private def box23068_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram135_run32 0 0 1 11 (104427669013725) false).map Grid.toRows)
private def box23068_14_gram135_left : Option (Grid 12) := box23068_14_gram135_leftRows.map Grid.ofRows
private theorem box23068_14_gram135_left_eq : splitChild? row23068Orientation.signs box23068_14_gram135_run32 0 0 1 11 (104427669013725) false = box23068_14_gram135_left := by decide +kernel

private def box23068_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram135_run32 0 0 1 11 (104427669013725) true).map Grid.toRows)
private def box23068_14_gram135_right : Option (Grid 12) := box23068_14_gram135_rightRows.map Grid.ofRows
private theorem box23068_14_gram135_right_eq : splitChild? row23068Orientation.signs box23068_14_gram135_run32 0 0 1 11 (104427669013725) true = box23068_14_gram135_right := by decide +kernel

private def box23068_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram135_left.bind (run row23068Orientation.signs 32 0xb185817587a485a47194a573547384a27532a5b184b174b154b1a2b142b1ba81ba71b4714371b751b7417321b460a3b843757194a17491745473a27342736052a5327532713265b174b1ba71b471b7514351b7417321432191b061b0b960b460a3b84297a1b47194605265b174b154b142b1ba71b471b751b741923191b061b0b490b960b46092609160b74042977194a184605265b174b1b7814061b751b32191b061b0b960b46091608430b21061b5719487538253605285b165b174b1b751b251b051))).map Grid.toRows)
private def box23068_14_gram136_run0 : Option (Grid 12) := box23068_14_gram136_run0Rows.map Grid.ofRows
private theorem box23068_14_gram136_run0_eq : (box23068_14_gram135_left.bind (run row23068Orientation.signs 32 0xb185817587a485a47194a573547384a27532a5b184b174b154b1a2b142b1ba81ba71b4714371b751b7417321b460a3b843757194a17491745473a27342736052a5327532713265b174b1ba71b471b7514351b7417321432191b061b0b960b460a3b84297a1b47194605265b174b154b142b1ba71b471b751b741923191b061b0b490b960b46092609160b74042977194a184605265b174b1b7814061b751b32191b061b0b960b46091608430b21061b5719487538253605285b165b174b1b751b251b051)) = box23068_14_gram136_run0 := by decide +kernel

private def box23068_14_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram136_run0.bind (run row23068Orientation.signs 32 0xb185817587a485a47194a573547384a27532a5b184b174b154b1a2b142b1ba81ba71b4714371b751b7417321b460a3b843757194a17491745473a27342736052a5327532713265b174b1ba71b471b7514351b7417321432191b061b0b960b460a3b84297a1b47194605265b174b154b142b1ba71b471b751b741923191b061b0b490b960))).map Grid.toRows)
private def box23068_14_gram136_run32 : Option (Grid 12) := box23068_14_gram136_run32Rows.map Grid.ofRows
private theorem box23068_14_gram136_run32_eq : (box23068_14_gram136_run0.bind (run row23068Orientation.signs 32 0xb185817587a485a47194a573547384a27532a5b184b174b154b1a2b142b1ba81ba71b4714371b751b7417321b460a3b843757194a17491745473a27342736052a5327532713265b174b1ba71b471b7514351b7417321432191b061b0b960b460a3b84297a1b47194605265b174b154b142b1ba71b471b751b741923191b061b0b490b960)) = box23068_14_gram136_run32 := by decide +kernel

private def box23068_14_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram136_run32.bind (run row23068Orientation.signs 32 0xb185817587a485a47194a573547384a27532a5b184b174b154b1a2b142b1ba81ba71b4714371b751b7417321b460a3b843757194a17491745473a27342736052a5327532))).map Grid.toRows)
private def box23068_14_gram136_run64 : Option (Grid 12) := box23068_14_gram136_run64Rows.map Grid.ofRows
private theorem box23068_14_gram136_run64_eq : (box23068_14_gram136_run32.bind (run row23068Orientation.signs 32 0xb185817587a485a47194a573547384a27532a5b184b174b154b1a2b142b1ba81ba71b4714371b751b7417321b460a3b843757194a17491745473a27342736052a5327532)) = box23068_14_gram136_run64 := by decide +kernel

private def box23068_14_gram136_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram136_run64.bind (run row23068Orientation.signs 2 0xb1858175))).map Grid.toRows)
private def box23068_14_gram136_run96 : Option (Grid 12) := box23068_14_gram136_run96Rows.map Grid.ofRows
private theorem box23068_14_gram136_run96_eq : (box23068_14_gram136_run64.bind (run row23068Orientation.signs 2 0xb1858175)) = box23068_14_gram136_run96 := by decide +kernel

private theorem box23068_14_gram136_run : box23068_14_gram135_left.bind (run row23068Orientation.signs 98 0xb185817587a485a47194a573547384a27532a5b184b174b154b1a2b142b1ba81ba71b4714371b751b7417321b460a3b843757194a17491745473a27342736052a5327532713265b174b1ba71b471b7514351b7417321432191b061b0b960b460a3b84297a1b47194605265b174b154b142b1ba71b471b751b741923191b061b0b490b960b46092609160b74042977194a184605265b174b1b7814061b751b32191b061b0b960b46091608430b21061b5719487538253605285b165b174b1b751b251b051) = box23068_14_gram136_run96 :=
  run_from_eq row23068Orientation.signs 32 66 0xb185817587a485a47194a573547384a27532a5b184b174b154b1a2b142b1ba81ba71b4714371b751b7417321b460a3b843757194a17491745473a27342736052a5327532713265b174b1ba71b471b7514351b7417321432191b061b0b960b460a3b84297a1b47194605265b174b154b142b1ba71b471b751b741923191b061b0b490b960b46092609160b74042977194a184605265b174b1b7814061b751b32191b061b0b960b46091608430b21061b5719487538253605285b165b174b1b751b251b051 box23068_14_gram136_run0_eq (run_from_eq row23068Orientation.signs 32 34 0xb185817587a485a47194a573547384a27532a5b184b174b154b1a2b142b1ba81ba71b4714371b751b7417321b460a3b843757194a17491745473a27342736052a5327532713265b174b1ba71b471b7514351b7417321432191b061b0b960b460a3b84297a1b47194605265b174b154b142b1ba71b471b751b741923191b061b0b490b960 box23068_14_gram136_run32_eq (run_from_eq row23068Orientation.signs 32 2 0xb185817587a485a47194a573547384a27532a5b184b174b154b1a2b142b1ba81ba71b4714371b751b7417321b460a3b843757194a17491745473a27342736052a5327532 box23068_14_gram136_run64_eq (box23068_14_gram136_run96_eq)))

def box23068_14_gram136 : Tree 12 := .close 98 0xb185817587a485a47194a573547384a27532a5b184b174b154b1a2b142b1ba81ba71b4714371b751b7417321b460a3b843757194a17491745473a27342736052a5327532713265b174b1ba71b471b7514351b7417321432191b061b0b960b460a3b84297a1b47194605265b174b154b142b1ba71b471b751b741923191b061b0b490b960b46092609160b74042977194a184605265b174b1b7814061b751b32191b061b0b960b46091608430b21061b5719487538253605285b165b174b1b751b251b051
private theorem box23068_14_gram136_checked : box23068_14_gram136.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram135_left = true :=
  Tree.checkToFrom_close_eq box23068_14_gram136_run (by decide +kernel)

private def box23068_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram135_right.bind (run row23068Orientation.signs 4 0xb18585b1853181b5))).map Grid.toRows)
private def box23068_14_gram137_run0 : Option (Grid 12) := box23068_14_gram137_run0Rows.map Grid.ofRows
private theorem box23068_14_gram137_run0_eq : (box23068_14_gram135_right.bind (run row23068Orientation.signs 4 0xb18585b1853181b5)) = box23068_14_gram137_run0 := by decide +kernel

private theorem box23068_14_gram137_run : box23068_14_gram135_right.bind (run row23068Orientation.signs 4 0xb18585b1853181b5) = box23068_14_gram137_run0 :=
  box23068_14_gram137_run0_eq

def box23068_14_gram137 : Tree 12 := .close 4 0xb18585b1853181b5
private theorem box23068_14_gram137_checked : box23068_14_gram137.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram135_right = true :=
  Tree.checkToFrom_close_eq box23068_14_gram137_run (by decide +kernel)

def box23068_14_gram135 : Tree 12 := .split 39 0x7132213032107194b7327532b2614351b32191b0b46091607450213032107094605275327032213032107450213032107532703254b1b2614061b25161b0b960b460213032107053b05121505310 1 11 (104427669013725) box23068_14_gram136 box23068_14_gram137
private theorem box23068_14_gram135_checked : box23068_14_gram135.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram134_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram135_run box23068_14_gram135_left_eq box23068_14_gram135_right_eq box23068_14_gram136_checked box23068_14_gram137_checked

private def box23068_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram134_right.bind (run row23068Orientation.signs 5 0x75327032321021505310))).map Grid.toRows)
private def box23068_14_gram138_run0 : Option (Grid 12) := box23068_14_gram138_run0Rows.map Grid.ofRows
private theorem box23068_14_gram138_run0_eq : (box23068_14_gram134_right.bind (run row23068Orientation.signs 5 0x75327032321021505310)) = box23068_14_gram138_run0 := by decide +kernel

private theorem box23068_14_gram138_run : box23068_14_gram134_right.bind (run row23068Orientation.signs 5 0x75327032321021505310) = box23068_14_gram138_run0 :=
  box23068_14_gram138_run0_eq

private def box23068_14_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram138_run0 0 0 1 11 (104427669013725) false).map Grid.toRows)
private def box23068_14_gram138_left : Option (Grid 12) := box23068_14_gram138_leftRows.map Grid.ofRows
private theorem box23068_14_gram138_left_eq : splitChild? row23068Orientation.signs box23068_14_gram138_run0 0 0 1 11 (104427669013725) false = box23068_14_gram138_left := by decide +kernel

private def box23068_14_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram138_run0 0 0 1 11 (104427669013725) true).map Grid.toRows)
private def box23068_14_gram138_right : Option (Grid 12) := box23068_14_gram138_rightRows.map Grid.ofRows
private theorem box23068_14_gram138_right_eq : splitChild? row23068Orientation.signs box23068_14_gram138_run0 0 0 1 11 (104427669013725) true = box23068_14_gram138_right := by decide +kernel

private def box23068_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram138_left.bind (run row23068Orientation.signs 17 0x709465b154b1406191b061b0b960b4607450605265b154b1406161b0b46061b5b051))).map Grid.toRows)
private def box23068_14_gram139_run0 : Option (Grid 12) := box23068_14_gram139_run0Rows.map Grid.ofRows
private theorem box23068_14_gram139_run0_eq : (box23068_14_gram138_left.bind (run row23068Orientation.signs 17 0x709465b154b1406191b061b0b960b4607450605265b154b1406161b0b46061b5b051)) = box23068_14_gram139_run0 := by decide +kernel

private theorem box23068_14_gram139_run : box23068_14_gram138_left.bind (run row23068Orientation.signs 17 0x709465b154b1406191b061b0b960b4607450605265b154b1406161b0b46061b5b051) = box23068_14_gram139_run0 :=
  box23068_14_gram139_run0_eq

private def box23068_14_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram139_run0 0 0 0 5 (182474960777063) false).map Grid.toRows)
private def box23068_14_gram139_left : Option (Grid 12) := box23068_14_gram139_leftRows.map Grid.ofRows
private theorem box23068_14_gram139_left_eq : splitChild? row23068Orientation.signs box23068_14_gram139_run0 0 0 0 5 (182474960777063) false = box23068_14_gram139_left := by decide +kernel

private def box23068_14_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram139_run0 0 0 0 5 (182474960777063) true).map Grid.toRows)
private def box23068_14_gram139_right : Option (Grid 12) := box23068_14_gram139_rightRows.map Grid.ofRows
private theorem box23068_14_gram139_right_eq : splitChild? row23068Orientation.signs box23068_14_gram139_run0 0 0 0 5 (182474960777063) true = box23068_14_gram139_right := by decide +kernel

private def box23068_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram139_left.bind (run row23068Orientation.signs 32 0x81b585a4a573547381537532a5b185b184b174b154b1ba71b471b751b741b42173214321b460a3b8429743757194a17481536052a53275325432713285b165b174b154b1ba71b751b74192317321432191b061b0b960b46042977194a184917492b38153605285b165b174b1b471b751b74191b061b0b960b4609260b740843071947094815380536052b7327532713285b1406191b061b0b96074503210709465b2605275327032b3514351b251b0517450325021505310))).map Grid.toRows)
private def box23068_14_gram140_run0 : Option (Grid 12) := box23068_14_gram140_run0Rows.map Grid.ofRows
private theorem box23068_14_gram140_run0_eq : (box23068_14_gram139_left.bind (run row23068Orientation.signs 32 0x81b585a4a573547381537532a5b185b184b174b154b1ba71b471b751b741b42173214321b460a3b8429743757194a17481536052a53275325432713285b165b174b154b1ba71b751b74192317321432191b061b0b960b46042977194a184917492b38153605285b165b174b1b471b751b74191b061b0b960b4609260b740843071947094815380536052b7327532713285b1406191b061b0b96074503210709465b2605275327032b3514351b251b0517450325021505310)) = box23068_14_gram140_run0 := by decide +kernel

private def box23068_14_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram140_run0.bind (run row23068Orientation.signs 32 0x81b585a4a573547381537532a5b185b184b174b154b1ba71b471b751b741b42173214321b460a3b8429743757194a17481536052a53275325432713285b165b174b154b1ba71b751b74192317321432191b061b0b960b46042977194a184917492b38153605285b165b174b1b471b751b74191b061b0b960))).map Grid.toRows)
private def box23068_14_gram140_run32 : Option (Grid 12) := box23068_14_gram140_run32Rows.map Grid.ofRows
private theorem box23068_14_gram140_run32_eq : (box23068_14_gram140_run0.bind (run row23068Orientation.signs 32 0x81b585a4a573547381537532a5b185b184b174b154b1ba71b471b751b741b42173214321b460a3b8429743757194a17481536052a53275325432713285b165b174b154b1ba71b751b74192317321432191b061b0b960b46042977194a184917492b38153605285b165b174b1b471b751b74191b061b0b960)) = box23068_14_gram140_run32 := by decide +kernel

private def box23068_14_gram140_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram140_run32.bind (run row23068Orientation.signs 28 0x81b585a4a573547381537532a5b185b184b174b154b1ba71b471b751b741b42173214321b460a3b8429743757194a17481536052a5327532))).map Grid.toRows)
private def box23068_14_gram140_run64 : Option (Grid 12) := box23068_14_gram140_run64Rows.map Grid.ofRows
private theorem box23068_14_gram140_run64_eq : (box23068_14_gram140_run32.bind (run row23068Orientation.signs 28 0x81b585a4a573547381537532a5b185b184b174b154b1ba71b471b751b741b42173214321b460a3b8429743757194a17481536052a5327532)) = box23068_14_gram140_run64 := by decide +kernel

private theorem box23068_14_gram140_run : box23068_14_gram139_left.bind (run row23068Orientation.signs 92 0x81b585a4a573547381537532a5b185b184b174b154b1ba71b471b751b741b42173214321b460a3b8429743757194a17481536052a53275325432713285b165b174b154b1ba71b751b74192317321432191b061b0b960b46042977194a184917492b38153605285b165b174b1b471b751b74191b061b0b960b4609260b740843071947094815380536052b7327532713285b1406191b061b0b96074503210709465b2605275327032b3514351b251b0517450325021505310) = box23068_14_gram140_run64 :=
  run_from_eq row23068Orientation.signs 32 60 0x81b585a4a573547381537532a5b185b184b174b154b1ba71b471b751b741b42173214321b460a3b8429743757194a17481536052a53275325432713285b165b174b154b1ba71b751b74192317321432191b061b0b960b46042977194a184917492b38153605285b165b174b1b471b751b74191b061b0b960b4609260b740843071947094815380536052b7327532713285b1406191b061b0b96074503210709465b2605275327032b3514351b251b0517450325021505310 box23068_14_gram140_run0_eq (run_from_eq row23068Orientation.signs 32 28 0x81b585a4a573547381537532a5b185b184b174b154b1ba71b471b751b741b42173214321b460a3b8429743757194a17481536052a53275325432713285b165b174b154b1ba71b751b74192317321432191b061b0b960b46042977194a184917492b38153605285b165b174b1b471b751b74191b061b0b960 box23068_14_gram140_run32_eq (box23068_14_gram140_run64_eq))

def box23068_14_gram140 : Tree 12 := .close 92 0x81b585a4a573547381537532a5b185b184b174b154b1ba71b471b751b741b42173214321b460a3b8429743757194a17481536052a53275325432713285b165b174b154b1ba71b751b74192317321432191b061b0b960b46042977194a184917492b38153605285b165b174b1b471b751b74191b061b0b960b4609260b740843071947094815380536052b7327532713285b1406191b061b0b96074503210709465b2605275327032b3514351b251b0517450325021505310
private theorem box23068_14_gram140_checked : box23068_14_gram140.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram139_left = true :=
  Tree.checkToFrom_close_eq box23068_14_gram140_run (by decide +kernel)

private def box23068_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram139_right.bind (run row23068Orientation.signs 32 0xa54343a2a342a532a5b154b1a2b1ba81ba715471b75142314321b460a3b842a743757194a174a5735473a2737532713274b1a2b1ba81ba71b7514051b74173214321a3b842977194a1747532713274b154b1ba71b471b751b741923173217194a18474b1b471b751b74191b0b960b460719460527532713274b14061b75191b061b0b960b460843032107194b75365b26052b73275327132b3514351b251b0517450325021505310))).map Grid.toRows)
private def box23068_14_gram141_run0 : Option (Grid 12) := box23068_14_gram141_run0Rows.map Grid.ofRows
private theorem box23068_14_gram141_run0_eq : (box23068_14_gram139_right.bind (run row23068Orientation.signs 32 0xa54343a2a342a532a5b154b1a2b1ba81ba715471b75142314321b460a3b842a743757194a174a5735473a2737532713274b1a2b1ba81ba71b7514051b74173214321a3b842977194a1747532713274b154b1ba71b471b751b741923173217194a18474b1b471b751b74191b0b960b460719460527532713274b14061b75191b061b0b960b460843032107194b75365b26052b73275327132b3514351b251b0517450325021505310)) = box23068_14_gram141_run0 := by decide +kernel

private def box23068_14_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram141_run0.bind (run row23068Orientation.signs 32 0xa54343a2a342a532a5b154b1a2b1ba81ba715471b75142314321b460a3b842a743757194a174a5735473a2737532713274b1a2b1ba81ba71b7514051b74173214321a3b842977194a1747532713274b154b1ba71b471b751b741923173217194a18474b1b471b751))).map Grid.toRows)
private def box23068_14_gram141_run32 : Option (Grid 12) := box23068_14_gram141_run32Rows.map Grid.ofRows
private theorem box23068_14_gram141_run32_eq : (box23068_14_gram141_run0.bind (run row23068Orientation.signs 32 0xa54343a2a342a532a5b154b1a2b1ba81ba715471b75142314321b460a3b842a743757194a174a5735473a2737532713274b1a2b1ba81ba71b7514051b74173214321a3b842977194a1747532713274b154b1ba71b471b751b741923173217194a18474b1b471b751)) = box23068_14_gram141_run32 := by decide +kernel

private def box23068_14_gram141_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram141_run32.bind (run row23068Orientation.signs 20 0xa54343a2a342a532a5b154b1a2b1ba81ba715471b75142314321b460a3b842a743757194a174a573))).map Grid.toRows)
private def box23068_14_gram141_run64 : Option (Grid 12) := box23068_14_gram141_run64Rows.map Grid.ofRows
private theorem box23068_14_gram141_run64_eq : (box23068_14_gram141_run32.bind (run row23068Orientation.signs 20 0xa54343a2a342a532a5b154b1a2b1ba81ba715471b75142314321b460a3b842a743757194a174a573)) = box23068_14_gram141_run64 := by decide +kernel

private theorem box23068_14_gram141_run : box23068_14_gram139_right.bind (run row23068Orientation.signs 84 0xa54343a2a342a532a5b154b1a2b1ba81ba715471b75142314321b460a3b842a743757194a174a5735473a2737532713274b1a2b1ba81ba71b7514051b74173214321a3b842977194a1747532713274b154b1ba71b471b751b741923173217194a18474b1b471b751b74191b0b960b460719460527532713274b14061b75191b061b0b960b460843032107194b75365b26052b73275327132b3514351b251b0517450325021505310) = box23068_14_gram141_run64 :=
  run_from_eq row23068Orientation.signs 32 52 0xa54343a2a342a532a5b154b1a2b1ba81ba715471b75142314321b460a3b842a743757194a174a5735473a2737532713274b1a2b1ba81ba71b7514051b74173214321a3b842977194a1747532713274b154b1ba71b471b751b741923173217194a18474b1b471b751b74191b0b960b460719460527532713274b14061b75191b061b0b960b460843032107194b75365b26052b73275327132b3514351b251b0517450325021505310 box23068_14_gram141_run0_eq (run_from_eq row23068Orientation.signs 32 20 0xa54343a2a342a532a5b154b1a2b1ba81ba715471b75142314321b460a3b842a743757194a174a5735473a2737532713274b1a2b1ba81ba71b7514051b74173214321a3b842977194a1747532713274b154b1ba71b471b751b741923173217194a18474b1b471b751 box23068_14_gram141_run32_eq (box23068_14_gram141_run64_eq))

def box23068_14_gram141 : Tree 12 := .close 84 0xa54343a2a342a532a5b154b1a2b1ba81ba715471b75142314321b460a3b842a743757194a174a5735473a2737532713274b1a2b1ba81ba71b7514051b74173214321a3b842977194a1747532713274b154b1ba71b471b751b741923173217194a18474b1b471b751b74191b0b960b460719460527532713274b14061b75191b061b0b960b460843032107194b75365b26052b73275327132b3514351b251b0517450325021505310
private theorem box23068_14_gram141_checked : box23068_14_gram141.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram139_right = true :=
  Tree.checkToFrom_close_eq box23068_14_gram141_run (by decide +kernel)

def box23068_14_gram139 : Tree 12 := .split 17 0x709465b154b1406191b061b0b960b4607450605265b154b1406161b0b46061b5b051 0 5 (182474960777063) box23068_14_gram140 box23068_14_gram141
private theorem box23068_14_gram139_checked : box23068_14_gram139.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram138_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram139_run box23068_14_gram139_left_eq box23068_14_gram139_right_eq box23068_14_gram140_checked box23068_14_gram141_checked

private def box23068_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram138_right.bind (run row23068Orientation.signs 2 0x85b181b5))).map Grid.toRows)
private def box23068_14_gram142_run0 : Option (Grid 12) := box23068_14_gram142_run0Rows.map Grid.ofRows
private theorem box23068_14_gram142_run0_eq : (box23068_14_gram138_right.bind (run row23068Orientation.signs 2 0x85b181b5)) = box23068_14_gram142_run0 := by decide +kernel

private theorem box23068_14_gram142_run : box23068_14_gram138_right.bind (run row23068Orientation.signs 2 0x85b181b5) = box23068_14_gram142_run0 :=
  box23068_14_gram142_run0_eq

private def box23068_14_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram142_run0 0 0 0 5 (182474960777063) false).map Grid.toRows)
private def box23068_14_gram142_left : Option (Grid 12) := box23068_14_gram142_leftRows.map Grid.ofRows
private theorem box23068_14_gram142_left_eq : splitChild? row23068Orientation.signs box23068_14_gram142_run0 0 0 0 5 (182474960777063) false = box23068_14_gram142_left := by decide +kernel

private def box23068_14_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram142_run0 0 0 0 5 (182474960777063) true).map Grid.toRows)
private def box23068_14_gram142_right : Option (Grid 12) := box23068_14_gram142_rightRows.map Grid.ofRows
private theorem box23068_14_gram142_right_eq : splitChild? row23068Orientation.signs box23068_14_gram142_run0 0 0 0 5 (182474960777063) true = box23068_14_gram142_right := by decide +kernel

private def box23068_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram142_left.bind (run row23068Orientation.signs 4 0xb185815385315310))).map Grid.toRows)
private def box23068_14_gram143_run0 : Option (Grid 12) := box23068_14_gram143_run0Rows.map Grid.ofRows
private theorem box23068_14_gram143_run0_eq : (box23068_14_gram142_left.bind (run row23068Orientation.signs 4 0xb185815385315310)) = box23068_14_gram143_run0 := by decide +kernel

private theorem box23068_14_gram143_run : box23068_14_gram142_left.bind (run row23068Orientation.signs 4 0xb185815385315310) = box23068_14_gram143_run0 :=
  box23068_14_gram143_run0_eq

def box23068_14_gram143 : Tree 12 := .close 4 0xb185815385315310
private theorem box23068_14_gram143_checked : box23068_14_gram143.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram142_left = true :=
  Tree.checkToFrom_close_eq box23068_14_gram143_run (by decide +kernel)

private def box23068_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram142_right.bind (run row23068Orientation.signs 5 0xb185853181b585315310))).map Grid.toRows)
private def box23068_14_gram144_run0 : Option (Grid 12) := box23068_14_gram144_run0Rows.map Grid.ofRows
private theorem box23068_14_gram144_run0_eq : (box23068_14_gram142_right.bind (run row23068Orientation.signs 5 0xb185853181b585315310)) = box23068_14_gram144_run0 := by decide +kernel

private theorem box23068_14_gram144_run : box23068_14_gram142_right.bind (run row23068Orientation.signs 5 0xb185853181b585315310) = box23068_14_gram144_run0 :=
  box23068_14_gram144_run0_eq

def box23068_14_gram144 : Tree 12 := .close 5 0xb185853181b585315310
private theorem box23068_14_gram144_checked : box23068_14_gram144.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram142_right = true :=
  Tree.checkToFrom_close_eq box23068_14_gram144_run (by decide +kernel)

def box23068_14_gram142 : Tree 12 := .split 2 0x85b181b5 0 5 (182474960777063) box23068_14_gram143 box23068_14_gram144
private theorem box23068_14_gram142_checked : box23068_14_gram142.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram138_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram142_run box23068_14_gram142_left_eq box23068_14_gram142_right_eq box23068_14_gram143_checked box23068_14_gram144_checked

def box23068_14_gram138 : Tree 12 := .split 5 0x75327032321021505310 1 11 (104427669013725) box23068_14_gram139 box23068_14_gram142
private theorem box23068_14_gram138_checked : box23068_14_gram138.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram134_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram138_run box23068_14_gram138_left_eq box23068_14_gram138_right_eq box23068_14_gram139_checked box23068_14_gram142_checked

def box23068_14_gram134 : Tree 12 := .split 3 0x81b561b5b781 0 5 (177104068583975) box23068_14_gram135 box23068_14_gram138
theorem box23068_14_gram134_checked : box23068_14_gram134.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram114_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram134_run box23068_14_gram134_left_eq box23068_14_gram134_right_eq box23068_14_gram135_checked box23068_14_gram138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
