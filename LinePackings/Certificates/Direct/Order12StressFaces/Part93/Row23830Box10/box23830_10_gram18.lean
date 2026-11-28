module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box10.Bounds

/-! # Gram checks for row 23830 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram6_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_10_gram18_run0 : Option (Grid 12) := box23830_10_gram18_run0Rows.map Grid.ofRows
private theorem box23830_10_gram18_run0_eq : (box23830_10_gram6_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_10_gram18_run0 := by decide +kernel

private theorem box23830_10_gram18_run : box23830_10_gram6_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_10_gram18_run0 :=
  box23830_10_gram18_run0_eq

private def box23830_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram18_run0 0 0 1 11 (80104302276107) false).map Grid.toRows)
private def box23830_10_gram18_left : Option (Grid 12) := box23830_10_gram18_leftRows.map Grid.ofRows
private theorem box23830_10_gram18_left_eq : splitChild? row23830Orientation.signs box23830_10_gram18_run0 0 0 1 11 (80104302276107) false = box23830_10_gram18_left := by decide +kernel

private def box23830_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram18_run0 0 0 1 11 (80104302276107) true).map Grid.toRows)
private def box23830_10_gram18_right : Option (Grid 12) := box23830_10_gram18_rightRows.map Grid.ofRows
private theorem box23830_10_gram18_right_eq : splitChild? row23830Orientation.signs box23830_10_gram18_run0 0 0 1 11 (80104302276107) true = box23830_10_gram18_right := by decide +kernel

private def box23830_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram18_left.bind (run row23830Orientation.signs 11 0x703294b032404253904394b090434351405154b1b051))).map Grid.toRows)
private def box23830_10_gram19_run0 : Option (Grid 12) := box23830_10_gram19_run0Rows.map Grid.ofRows
private theorem box23830_10_gram19_run0_eq : (box23830_10_gram18_left.bind (run row23830Orientation.signs 11 0x703294b032404253904394b090434351405154b1b051)) = box23830_10_gram19_run0 := by decide +kernel

private theorem box23830_10_gram19_run : box23830_10_gram18_left.bind (run row23830Orientation.signs 11 0x703294b032404253904394b090434351405154b1b051) = box23830_10_gram19_run0 :=
  box23830_10_gram19_run0_eq

private def box23830_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram19_run0 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box23830_10_gram19_left : Option (Grid 12) := box23830_10_gram19_leftRows.map Grid.ofRows
private theorem box23830_10_gram19_left_eq : splitChild? row23830Orientation.signs box23830_10_gram19_run0 0 0 0 5 (197108018355788) false = box23830_10_gram19_left := by decide +kernel

private def box23830_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram19_run0 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box23830_10_gram19_right : Option (Grid 12) := box23830_10_gram19_rightRows.map Grid.ofRows
private theorem box23830_10_gram19_right_eq : splitChild? row23830Orientation.signs box23830_10_gram19_run0 0 0 0 5 (197108018355788) true = box23830_10_gram19_right := by decide +kernel

private def box23830_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram19_left.bind (run row23830Orientation.signs 32 0x65b8658785767685867576a46572756286b165b164b0b690742064a774a67685867576a47094904365726172976286b165b1972194b064b061b0b690742064a774a67685867576a470949243904386726572617297627642753286b165b1742074a676a47094617297627642972194b064b091b061b0b690649092409140742074a676a470948253425392439043976276427132972194b064b091b0b6906490924032409140742074a6738576a442539243904376427532703294b064b0b69064903240742074a6738576a442539043764275327432703294b064b0b690649032407420738542539043864275328432703294b064b0b6903240712073858253425390434351b051405121505310))).map Grid.toRows)
private def box23830_10_gram20_run0 : Option (Grid 12) := box23830_10_gram20_run0Rows.map Grid.ofRows
private theorem box23830_10_gram20_run0_eq : (box23830_10_gram19_left.bind (run row23830Orientation.signs 32 0x65b8658785767685867576a46572756286b165b164b0b690742064a774a67685867576a47094904365726172976286b165b1972194b064b061b0b690742064a774a67685867576a470949243904386726572617297627642753286b165b1742074a676a47094617297627642972194b064b091b061b0b690649092409140742074a676a470948253425392439043976276427132972194b064b091b0b6906490924032409140742074a6738576a442539243904376427532703294b064b0b69064903240742074a6738576a442539043764275327432703294b064b0b690649032407420738542539043864275328432703294b064b0b6903240712073858253425390434351b051405121505310)) = box23830_10_gram20_run0 := by decide +kernel

private def box23830_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram20_run0.bind (run row23830Orientation.signs 32 0x65b8658785767685867576a46572756286b165b164b0b690742064a774a67685867576a47094904365726172976286b165b1972194b064b061b0b690742064a774a67685867576a470949243904386726572617297627642753286b165b1742074a676a47094617297627642972194b064b091b061b0b690649092409140742074a676a470948253425392439043976276427132972194b064b091b0b6906490924032409140742074a6738576a442539243904376427532703294b064b0b69064903240742074a6738576a44253))).map Grid.toRows)
private def box23830_10_gram20_run32 : Option (Grid 12) := box23830_10_gram20_run32Rows.map Grid.ofRows
private theorem box23830_10_gram20_run32_eq : (box23830_10_gram20_run0.bind (run row23830Orientation.signs 32 0x65b8658785767685867576a46572756286b165b164b0b690742064a774a67685867576a47094904365726172976286b165b1972194b064b061b0b690742064a774a67685867576a470949243904386726572617297627642753286b165b1742074a676a47094617297627642972194b064b091b061b0b690649092409140742074a676a470948253425392439043976276427132972194b064b091b0b6906490924032409140742074a6738576a442539243904376427532703294b064b0b69064903240742074a6738576a44253)) = box23830_10_gram20_run32 := by decide +kernel

private def box23830_10_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram20_run32.bind (run row23830Orientation.signs 32 0x65b8658785767685867576a46572756286b165b164b0b690742064a774a67685867576a47094904365726172976286b165b1972194b064b061b0b690742064a774a67685867576a470949243904386726572617297627642753286b165b1742074a676a47094617297627642972194b064b091b061b0b690649092409140742074a676a470948253425392439043))).map Grid.toRows)
private def box23830_10_gram20_run64 : Option (Grid 12) := box23830_10_gram20_run64Rows.map Grid.ofRows
private theorem box23830_10_gram20_run64_eq : (box23830_10_gram20_run32.bind (run row23830Orientation.signs 32 0x65b8658785767685867576a46572756286b165b164b0b690742064a774a67685867576a47094904365726172976286b165b1972194b064b061b0b690742064a774a67685867576a470949243904386726572617297627642753286b165b1742074a676a47094617297627642972194b064b091b061b0b690649092409140742074a676a470948253425392439043)) = box23830_10_gram20_run64 := by decide +kernel

private def box23830_10_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram20_run64.bind (run row23830Orientation.signs 32 0x65b8658785767685867576a46572756286b165b164b0b690742064a774a67685867576a47094904365726172976286b165b1972194b064b061b0b690742064a774a67685867576a4709492439043))).map Grid.toRows)
private def box23830_10_gram20_run96 : Option (Grid 12) := box23830_10_gram20_run96Rows.map Grid.ofRows
private theorem box23830_10_gram20_run96_eq : (box23830_10_gram20_run64.bind (run row23830Orientation.signs 32 0x65b8658785767685867576a46572756286b165b164b0b690742064a774a67685867576a47094904365726172976286b165b1972194b064b061b0b690742064a774a67685867576a4709492439043)) = box23830_10_gram20_run96 := by decide +kernel

private def box23830_10_gram20_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram20_run96.bind (run row23830Orientation.signs 7 0x65b8658785767685867576a46572))).map Grid.toRows)
private def box23830_10_gram20_run128 : Option (Grid 12) := box23830_10_gram20_run128Rows.map Grid.ofRows
private theorem box23830_10_gram20_run128_eq : (box23830_10_gram20_run96.bind (run row23830Orientation.signs 7 0x65b8658785767685867576a46572)) = box23830_10_gram20_run128 := by decide +kernel

private theorem box23830_10_gram20_run : box23830_10_gram19_left.bind (run row23830Orientation.signs 135 0x65b8658785767685867576a46572756286b165b164b0b690742064a774a67685867576a47094904365726172976286b165b1972194b064b061b0b690742064a774a67685867576a470949243904386726572617297627642753286b165b1742074a676a47094617297627642972194b064b091b061b0b690649092409140742074a676a470948253425392439043976276427132972194b064b091b0b6906490924032409140742074a6738576a442539243904376427532703294b064b0b69064903240742074a6738576a442539043764275327432703294b064b0b690649032407420738542539043864275328432703294b064b0b6903240712073858253425390434351b051405121505310) = box23830_10_gram20_run128 :=
  run_from_eq row23830Orientation.signs 32 103 0x65b8658785767685867576a46572756286b165b164b0b690742064a774a67685867576a47094904365726172976286b165b1972194b064b061b0b690742064a774a67685867576a470949243904386726572617297627642753286b165b1742074a676a47094617297627642972194b064b091b061b0b690649092409140742074a676a470948253425392439043976276427132972194b064b091b0b6906490924032409140742074a6738576a442539243904376427532703294b064b0b69064903240742074a6738576a442539043764275327432703294b064b0b690649032407420738542539043864275328432703294b064b0b6903240712073858253425390434351b051405121505310 box23830_10_gram20_run0_eq (run_from_eq row23830Orientation.signs 32 71 0x65b8658785767685867576a46572756286b165b164b0b690742064a774a67685867576a47094904365726172976286b165b1972194b064b061b0b690742064a774a67685867576a470949243904386726572617297627642753286b165b1742074a676a47094617297627642972194b064b091b061b0b690649092409140742074a676a470948253425392439043976276427132972194b064b091b0b6906490924032409140742074a6738576a442539243904376427532703294b064b0b69064903240742074a6738576a44253 box23830_10_gram20_run32_eq (run_from_eq row23830Orientation.signs 32 39 0x65b8658785767685867576a46572756286b165b164b0b690742064a774a67685867576a47094904365726172976286b165b1972194b064b061b0b690742064a774a67685867576a470949243904386726572617297627642753286b165b1742074a676a47094617297627642972194b064b091b061b0b690649092409140742074a676a470948253425392439043 box23830_10_gram20_run64_eq (run_from_eq row23830Orientation.signs 32 7 0x65b8658785767685867576a46572756286b165b164b0b690742064a774a67685867576a47094904365726172976286b165b1972194b064b061b0b690742064a774a67685867576a4709492439043 box23830_10_gram20_run96_eq (box23830_10_gram20_run128_eq))))

def box23830_10_gram20 : Tree 12 := .close 135 0x65b8658785767685867576a46572756286b165b164b0b690742064a774a67685867576a47094904365726172976286b165b1972194b064b061b0b690742064a774a67685867576a470949243904386726572617297627642753286b165b1742074a676a47094617297627642972194b064b091b061b0b690649092409140742074a676a470948253425392439043976276427132972194b064b091b0b6906490924032409140742074a6738576a442539243904376427532703294b064b0b69064903240742074a6738576a442539043764275327432703294b064b0b690649032407420738542539043864275328432703294b064b0b6903240712073858253425390434351b051405121505310
private theorem box23830_10_gram20_checked : box23830_10_gram20.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram20_run (by decide +kernel)

private def box23830_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram19_right.bind (run row23830Orientation.signs 15 0x904394b064903240904394b086b94253805390434351b0514051b6905310))).map Grid.toRows)
private def box23830_10_gram21_run0 : Option (Grid 12) := box23830_10_gram21_run0Rows.map Grid.ofRows
private theorem box23830_10_gram21_run0_eq : (box23830_10_gram19_right.bind (run row23830Orientation.signs 15 0x904394b064903240904394b086b94253805390434351b0514051b6905310)) = box23830_10_gram21_run0 := by decide +kernel

private theorem box23830_10_gram21_run : box23830_10_gram19_right.bind (run row23830Orientation.signs 15 0x904394b064903240904394b086b94253805390434351b0514051b6905310) = box23830_10_gram21_run0 :=
  box23830_10_gram21_run0_eq

private def box23830_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram21_run0 0 0 1 11 (74534443934921) false).map Grid.toRows)
private def box23830_10_gram21_left : Option (Grid 12) := box23830_10_gram21_leftRows.map Grid.ofRows
private theorem box23830_10_gram21_left_eq : splitChild? row23830Orientation.signs box23830_10_gram21_run0 0 0 1 11 (74534443934921) false = box23830_10_gram21_left := by decide +kernel

private def box23830_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram21_run0 0 0 1 11 (74534443934921) true).map Grid.toRows)
private def box23830_10_gram21_right : Option (Grid 12) := box23830_10_gram21_rightRows.map Grid.ofRows
private theorem box23830_10_gram21_right_eq : splitChild? row23830Orientation.signs box23830_10_gram21_run0 0 0 1 11 (74534443934921) true = box23830_10_gram21_right := by decide +kernel

private def box23830_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram21_left.bind (run row23830Orientation.signs 32 0x8076867576a47094609497439043657260729762756276427042703286b165b194b064b061b0b690b6409240742064a774a676a442539043764274324351405194b064b0b69064903240742073854253904385b154b140b1b051))).map Grid.toRows)
private def box23830_10_gram22_run0 : Option (Grid 12) := box23830_10_gram22_run0Rows.map Grid.ofRows
private theorem box23830_10_gram22_run0_eq : (box23830_10_gram21_left.bind (run row23830Orientation.signs 32 0x8076867576a47094609497439043657260729762756276427042703286b165b194b064b061b0b690b6409240742064a774a676a442539043764274324351405194b064b0b69064903240742073854253904385b154b140b1b051)) = box23830_10_gram22_run0 := by decide +kernel

private def box23830_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram22_run0.bind (run row23830Orientation.signs 13 0x8076867576a47094609497439043657260729762756276427042))).map Grid.toRows)
private def box23830_10_gram22_run32 : Option (Grid 12) := box23830_10_gram22_run32Rows.map Grid.ofRows
private theorem box23830_10_gram22_run32_eq : (box23830_10_gram22_run0.bind (run row23830Orientation.signs 13 0x8076867576a47094609497439043657260729762756276427042)) = box23830_10_gram22_run32 := by decide +kernel

private theorem box23830_10_gram22_run : box23830_10_gram21_left.bind (run row23830Orientation.signs 45 0x8076867576a47094609497439043657260729762756276427042703286b165b194b064b061b0b690b6409240742064a774a676a442539043764274324351405194b064b0b69064903240742073854253904385b154b140b1b051) = box23830_10_gram22_run32 :=
  run_from_eq row23830Orientation.signs 32 13 0x8076867576a47094609497439043657260729762756276427042703286b165b194b064b061b0b690b6409240742064a774a676a442539043764274324351405194b064b0b69064903240742073854253904385b154b140b1b051 box23830_10_gram22_run0_eq (box23830_10_gram22_run32_eq)

def box23830_10_gram22 : Tree 12 := .close 45 0x8076867576a47094609497439043657260729762756276427042703286b165b194b064b061b0b690b6409240742064a774a676a442539043764274324351405194b064b0b69064903240742073854253904385b154b140b1b051
private theorem box23830_10_gram22_checked : box23830_10_gram22.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram22_run (by decide +kernel)

private def box23830_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram21_right.bind (run row23830Orientation.signs 32 0x907697a476a47094a9646493974373b863b864a774a68675b76576a465729762764286b165b194b064b061b0b690742063b964a774a676a442539043764274324351405194b064b0b6909240324074207385425385b154b1b351b051))).map Grid.toRows)
private def box23830_10_gram23_run0 : Option (Grid 12) := box23830_10_gram23_run0Rows.map Grid.ofRows
private theorem box23830_10_gram23_run0_eq : (box23830_10_gram21_right.bind (run row23830Orientation.signs 32 0x907697a476a47094a9646493974373b863b864a774a68675b76576a465729762764286b165b194b064b061b0b690742063b964a774a676a442539043764274324351405194b064b0b6909240324074207385425385b154b1b351b051)) = box23830_10_gram23_run0 := by decide +kernel

private def box23830_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram23_run0.bind (run row23830Orientation.signs 14 0x907697a476a47094a9646493974373b863b864a774a68675b76576a4))).map Grid.toRows)
private def box23830_10_gram23_run32 : Option (Grid 12) := box23830_10_gram23_run32Rows.map Grid.ofRows
private theorem box23830_10_gram23_run32_eq : (box23830_10_gram23_run0.bind (run row23830Orientation.signs 14 0x907697a476a47094a9646493974373b863b864a774a68675b76576a4)) = box23830_10_gram23_run32 := by decide +kernel

private theorem box23830_10_gram23_run : box23830_10_gram21_right.bind (run row23830Orientation.signs 46 0x907697a476a47094a9646493974373b863b864a774a68675b76576a465729762764286b165b194b064b061b0b690742063b964a774a676a442539043764274324351405194b064b0b6909240324074207385425385b154b1b351b051) = box23830_10_gram23_run32 :=
  run_from_eq row23830Orientation.signs 32 14 0x907697a476a47094a9646493974373b863b864a774a68675b76576a465729762764286b165b194b064b061b0b690742063b964a774a676a442539043764274324351405194b064b0b6909240324074207385425385b154b1b351b051 box23830_10_gram23_run0_eq (box23830_10_gram23_run32_eq)

def box23830_10_gram23 : Tree 12 := .close 46 0x907697a476a47094a9646493974373b863b864a774a68675b76576a465729762764286b165b194b064b061b0b690742063b964a774a676a442539043764274324351405194b064b0b6909240324074207385425385b154b1b351b051
private theorem box23830_10_gram23_checked : box23830_10_gram23.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram23_run (by decide +kernel)

def box23830_10_gram21 : Tree 12 := .split 15 0x904394b064903240904394b086b94253805390434351b0514051b6905310 1 11 (74534443934921) box23830_10_gram22 box23830_10_gram23
private theorem box23830_10_gram21_checked : box23830_10_gram21.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram21_run box23830_10_gram21_left_eq box23830_10_gram21_right_eq box23830_10_gram22_checked box23830_10_gram23_checked

def box23830_10_gram19 : Tree 12 := .split 11 0x703294b032404253904394b090434351405154b1b051 0 5 (197108018355788) box23830_10_gram20 box23830_10_gram21
private theorem box23830_10_gram19_checked : box23830_10_gram19.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram19_run box23830_10_gram19_left_eq box23830_10_gram19_right_eq box23830_10_gram20_checked box23830_10_gram21_checked

private def box23830_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram18_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_10_gram24_run0 : Option (Grid 12) := box23830_10_gram24_run0Rows.map Grid.ofRows
private theorem box23830_10_gram24_run0_eq : (box23830_10_gram18_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_10_gram24_run0 := by decide +kernel

private theorem box23830_10_gram24_run : box23830_10_gram18_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_10_gram24_run0 :=
  box23830_10_gram24_run0_eq

private def box23830_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram24_run0 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box23830_10_gram24_left : Option (Grid 12) := box23830_10_gram24_leftRows.map Grid.ofRows
private theorem box23830_10_gram24_left_eq : splitChild? row23830Orientation.signs box23830_10_gram24_run0 0 0 0 5 (197108018355788) false = box23830_10_gram24_left := by decide +kernel

private def box23830_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram24_run0 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box23830_10_gram24_right : Option (Grid 12) := box23830_10_gram24_rightRows.map Grid.ofRows
private theorem box23830_10_gram24_right_eq : splitChild? row23830Orientation.signs box23830_10_gram24_run0 0 0 0 5 (197108018355788) true = box23830_10_gram24_right := by decide +kernel

private def box23830_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram24_left.bind (run row23830Orientation.signs 16 0x7032649032404253904394b032404253904394b0904394b04351b05140515310))).map Grid.toRows)
private def box23830_10_gram25_run0 : Option (Grid 12) := box23830_10_gram25_run0Rows.map Grid.ofRows
private theorem box23830_10_gram25_run0_eq : (box23830_10_gram24_left.bind (run row23830Orientation.signs 16 0x7032649032404253904394b032404253904394b0904394b04351b05140515310)) = box23830_10_gram25_run0 := by decide +kernel

private theorem box23830_10_gram25_run : box23830_10_gram24_left.bind (run row23830Orientation.signs 16 0x7032649032404253904394b032404253904394b0904394b04351b05140515310) = box23830_10_gram25_run0 :=
  box23830_10_gram25_run0_eq

private def box23830_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram25_run0 0 0 1 11 (85674160617293) false).map Grid.toRows)
private def box23830_10_gram25_left : Option (Grid 12) := box23830_10_gram25_leftRows.map Grid.ofRows
private theorem box23830_10_gram25_left_eq : splitChild? row23830Orientation.signs box23830_10_gram25_run0 0 0 1 11 (85674160617293) false = box23830_10_gram25_left := by decide +kernel

private def box23830_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram25_run0 0 0 1 11 (85674160617293) true).map Grid.toRows)
private def box23830_10_gram25_right : Option (Grid 12) := box23830_10_gram25_rightRows.map Grid.ofRows
private theorem box23830_10_gram25_right_eq : splitChild? row23830Orientation.signs box23830_10_gram25_run0 0 0 1 11 (85674160617293) true = box23830_10_gram25_right := by decide +kernel

private def box23830_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram25_left.bind (run row23830Orientation.signs 32 0xa974a9649764974394b064b0b690742064a774a676a4425390439762764294b064b0b690649092403240742074a676a442539043764274324351405194b064b0b690324074207385425385b154b1b051))).map Grid.toRows)
private def box23830_10_gram26_run0 : Option (Grid 12) := box23830_10_gram26_run0Rows.map Grid.ofRows
private theorem box23830_10_gram26_run0_eq : (box23830_10_gram25_left.bind (run row23830Orientation.signs 32 0xa974a9649764974394b064b0b690742064a774a676a4425390439762764294b064b0b690649092403240742074a676a442539043764274324351405194b064b0b690324074207385425385b154b1b051)) = box23830_10_gram26_run0 := by decide +kernel

private def box23830_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram26_run0.bind (run row23830Orientation.signs 8 0xa974a9649764974394b064b0b6907420))).map Grid.toRows)
private def box23830_10_gram26_run32 : Option (Grid 12) := box23830_10_gram26_run32Rows.map Grid.ofRows
private theorem box23830_10_gram26_run32_eq : (box23830_10_gram26_run0.bind (run row23830Orientation.signs 8 0xa974a9649764974394b064b0b6907420)) = box23830_10_gram26_run32 := by decide +kernel

private theorem box23830_10_gram26_run : box23830_10_gram25_left.bind (run row23830Orientation.signs 40 0xa974a9649764974394b064b0b690742064a774a676a4425390439762764294b064b0b690649092403240742074a676a442539043764274324351405194b064b0b690324074207385425385b154b1b051) = box23830_10_gram26_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0xa974a9649764974394b064b0b690742064a774a676a4425390439762764294b064b0b690649092403240742074a676a442539043764274324351405194b064b0b690324074207385425385b154b1b051 box23830_10_gram26_run0_eq (box23830_10_gram26_run32_eq)

def box23830_10_gram26 : Tree 12 := .close 40 0xa974a9649764974394b064b0b690742064a774a676a4425390439762764294b064b0b690649092403240742074a676a442539043764274324351405194b064b0b690324074207385425385b154b1b051
private theorem box23830_10_gram26_checked : box23830_10_gram26.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram26_run (by decide +kernel)

private def box23830_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram25_right.bind (run row23830Orientation.signs 31 0x60a4a0946094a964a07264a774a6a296a27676a4764294b064b0b69064909240742074a676a44253904376424351405194b064b0b6907420425354b1b051))).map Grid.toRows)
private def box23830_10_gram27_run0 : Option (Grid 12) := box23830_10_gram27_run0Rows.map Grid.ofRows
private theorem box23830_10_gram27_run0_eq : (box23830_10_gram25_right.bind (run row23830Orientation.signs 31 0x60a4a0946094a964a07264a774a6a296a27676a4764294b064b0b69064909240742074a676a44253904376424351405194b064b0b6907420425354b1b051)) = box23830_10_gram27_run0 := by decide +kernel

private theorem box23830_10_gram27_run : box23830_10_gram25_right.bind (run row23830Orientation.signs 31 0x60a4a0946094a964a07264a774a6a296a27676a4764294b064b0b69064909240742074a676a44253904376424351405194b064b0b6907420425354b1b051) = box23830_10_gram27_run0 :=
  box23830_10_gram27_run0_eq

def box23830_10_gram27 : Tree 12 := .close 31 0x60a4a0946094a964a07264a774a6a296a27676a4764294b064b0b69064909240742074a676a44253904376424351405194b064b0b6907420425354b1b051
private theorem box23830_10_gram27_checked : box23830_10_gram27.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram27_run (by decide +kernel)

def box23830_10_gram25 : Tree 12 := .split 16 0x7032649032404253904394b032404253904394b0904394b04351b05140515310 1 11 (85674160617293) box23830_10_gram26 box23830_10_gram27
private theorem box23830_10_gram25_checked : box23830_10_gram25.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram25_run box23830_10_gram25_left_eq box23830_10_gram25_right_eq box23830_10_gram26_checked box23830_10_gram27_checked

private def box23830_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram24_right.bind (run row23830Orientation.signs 13 0x703294b032404253904394b0904394b090434351b05140515310))).map Grid.toRows)
private def box23830_10_gram28_run0 : Option (Grid 12) := box23830_10_gram28_run0Rows.map Grid.ofRows
private theorem box23830_10_gram28_run0_eq : (box23830_10_gram24_right.bind (run row23830Orientation.signs 13 0x703294b032404253904394b0904394b090434351b05140515310)) = box23830_10_gram28_run0 := by decide +kernel

private theorem box23830_10_gram28_run : box23830_10_gram24_right.bind (run row23830Orientation.signs 13 0x703294b032404253904394b0904394b090434351b05140515310) = box23830_10_gram28_run0 :=
  box23830_10_gram28_run0_eq

private def box23830_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram28_run0 0 0 1 11 (85674160617293) false).map Grid.toRows)
private def box23830_10_gram28_left : Option (Grid 12) := box23830_10_gram28_leftRows.map Grid.ofRows
private theorem box23830_10_gram28_left_eq : splitChild? row23830Orientation.signs box23830_10_gram28_run0 0 0 1 11 (85674160617293) false = box23830_10_gram28_left := by decide +kernel

private def box23830_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram28_run0 0 0 1 11 (85674160617293) true).map Grid.toRows)
private def box23830_10_gram28_right : Option (Grid 12) := box23830_10_gram28_rightRows.map Grid.ofRows
private theorem box23830_10_gram28_right_eq : splitChild? row23830Orientation.signs box23830_10_gram28_run0 0 0 1 11 (85674160617293) true = box23830_10_gram28_right := by decide +kernel

private def box23830_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram28_left.bind (run row23830Orientation.signs 32 0xa943a372a96073b8a276b76576a4a394a094a964904365926572a072951064a774a6a296a27676a4954392437642743294b064b091b0b69064909240324074204253904370324351405194b032407385425354b1b351b051))).map Grid.toRows)
private def box23830_10_gram29_run0 : Option (Grid 12) := box23830_10_gram29_run0Rows.map Grid.ofRows
private theorem box23830_10_gram29_run0_eq : (box23830_10_gram28_left.bind (run row23830Orientation.signs 32 0xa943a372a96073b8a276b76576a4a394a094a964904365926572a072951064a774a6a296a27676a4954392437642743294b064b091b0b69064909240324074204253904370324351405194b032407385425354b1b351b051)) = box23830_10_gram29_run0 := by decide +kernel

private def box23830_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram29_run0.bind (run row23830Orientation.signs 12 0xa943a372a96073b8a276b76576a4a394a094a96490436592))).map Grid.toRows)
private def box23830_10_gram29_run32 : Option (Grid 12) := box23830_10_gram29_run32Rows.map Grid.ofRows
private theorem box23830_10_gram29_run32_eq : (box23830_10_gram29_run0.bind (run row23830Orientation.signs 12 0xa943a372a96073b8a276b76576a4a394a094a96490436592)) = box23830_10_gram29_run32 := by decide +kernel

private theorem box23830_10_gram29_run : box23830_10_gram28_left.bind (run row23830Orientation.signs 44 0xa943a372a96073b8a276b76576a4a394a094a964904365926572a072951064a774a6a296a27676a4954392437642743294b064b091b0b69064909240324074204253904370324351405194b032407385425354b1b351b051) = box23830_10_gram29_run32 :=
  run_from_eq row23830Orientation.signs 32 12 0xa943a372a96073b8a276b76576a4a394a094a964904365926572a072951064a774a6a296a27676a4954392437642743294b064b091b0b69064909240324074204253904370324351405194b032407385425354b1b351b051 box23830_10_gram29_run0_eq (box23830_10_gram29_run32_eq)

def box23830_10_gram29 : Tree 12 := .close 44 0xa943a372a96073b8a276b76576a4a394a094a964904365926572a072951064a774a6a296a27676a4954392437642743294b064b091b0b69064909240324074204253904370324351405194b032407385425354b1b351b051
private theorem box23830_10_gram29_checked : box23830_10_gram29.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram29_run (by decide +kernel)

private def box23830_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram28_right.bind (run row23830Orientation.signs 32 0xa943a372a960324073b842a774a6a296a276b76576a4a394a094a9646572a07275627642654194b064b061b0b6909240742064a774a6a296a27676a442539043764294b064b0b690649092403240742074a676a4425390437652703243514051654194b064b061b0b6906490324074204253904354b140b1b351b051))).map Grid.toRows)
private def box23830_10_gram30_run0 : Option (Grid 12) := box23830_10_gram30_run0Rows.map Grid.ofRows
private theorem box23830_10_gram30_run0_eq : (box23830_10_gram28_right.bind (run row23830Orientation.signs 32 0xa943a372a960324073b842a774a6a296a276b76576a4a394a094a9646572a07275627642654194b064b061b0b6909240742064a774a6a296a27676a442539043764294b064b0b690649092403240742074a676a4425390437652703243514051654194b064b061b0b6906490324074204253904354b140b1b351b051)) = box23830_10_gram30_run0 := by decide +kernel

private def box23830_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram30_run0.bind (run row23830Orientation.signs 30 0xa943a372a960324073b842a774a6a296a276b76576a4a394a094a9646572a07275627642654194b064b061b0b6909240742064a774a6a296a27676a4))).map Grid.toRows)
private def box23830_10_gram30_run32 : Option (Grid 12) := box23830_10_gram30_run32Rows.map Grid.ofRows
private theorem box23830_10_gram30_run32_eq : (box23830_10_gram30_run0.bind (run row23830Orientation.signs 30 0xa943a372a960324073b842a774a6a296a276b76576a4a394a094a9646572a07275627642654194b064b061b0b6909240742064a774a6a296a27676a4)) = box23830_10_gram30_run32 := by decide +kernel

private theorem box23830_10_gram30_run : box23830_10_gram28_right.bind (run row23830Orientation.signs 62 0xa943a372a960324073b842a774a6a296a276b76576a4a394a094a9646572a07275627642654194b064b061b0b6909240742064a774a6a296a27676a442539043764294b064b0b690649092403240742074a676a4425390437652703243514051654194b064b061b0b6906490324074204253904354b140b1b351b051) = box23830_10_gram30_run32 :=
  run_from_eq row23830Orientation.signs 32 30 0xa943a372a960324073b842a774a6a296a276b76576a4a394a094a9646572a07275627642654194b064b061b0b6909240742064a774a6a296a27676a442539043764294b064b0b690649092403240742074a676a4425390437652703243514051654194b064b061b0b6906490324074204253904354b140b1b351b051 box23830_10_gram30_run0_eq (box23830_10_gram30_run32_eq)

def box23830_10_gram30 : Tree 12 := .close 62 0xa943a372a960324073b842a774a6a296a276b76576a4a394a094a9646572a07275627642654194b064b061b0b6909240742064a774a6a296a27676a442539043764294b064b0b690649092403240742074a676a4425390437652703243514051654194b064b061b0b6906490324074204253904354b140b1b351b051
private theorem box23830_10_gram30_checked : box23830_10_gram30.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram30_run (by decide +kernel)

def box23830_10_gram28 : Tree 12 := .split 13 0x703294b032404253904394b0904394b090434351b05140515310 1 11 (85674160617293) box23830_10_gram29 box23830_10_gram30
private theorem box23830_10_gram28_checked : box23830_10_gram28.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram28_run box23830_10_gram28_left_eq box23830_10_gram28_right_eq box23830_10_gram29_checked box23830_10_gram30_checked

def box23830_10_gram24 : Tree 12 := .split 1 0x54b1 0 5 (197108018355788) box23830_10_gram25 box23830_10_gram28
private theorem box23830_10_gram24_checked : box23830_10_gram24.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram24_run box23830_10_gram24_left_eq box23830_10_gram24_right_eq box23830_10_gram25_checked box23830_10_gram28_checked

def box23830_10_gram18 : Tree 12 := .split 2 0x73855310 1 11 (80104302276107) box23830_10_gram19 box23830_10_gram24
theorem box23830_10_gram18_checked : box23830_10_gram18.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram18_run box23830_10_gram18_left_eq box23830_10_gram18_right_eq box23830_10_gram19_checked box23830_10_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
