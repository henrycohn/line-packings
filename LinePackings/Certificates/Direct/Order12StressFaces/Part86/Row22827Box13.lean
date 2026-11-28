module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22827 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22827_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22827Pattern row22827Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box22827_13_start : Option (Grid 12) := box22827_13_startRows.map Grid.ofRows
private theorem box22827_13_start_eq : (some (angleStart row22827Pattern row22827Cuts (209329421742506, 209698857649439))) = box22827_13_start := by decide +kernel

private def box22827_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_start.bind (run row22827Orientation.signs 20 0xb3752153543164902130321064b9b3a9b096b175218421539143a38273824382a082735143903280))).map Grid.toRows)
private def box22827_13_gram0_run0 : Option (Grid 12) := box22827_13_gram0_run0Rows.map Grid.ofRows
private theorem box22827_13_gram0_run0_eq : (box22827_13_start.bind (run row22827Orientation.signs 20 0xb3752153543164902130321064b9b3a9b096b175218421539143a38273824382a082735143903280)) = box22827_13_gram0_run0 := by decide +kernel

private theorem box22827_13_gram0_run : box22827_13_start.bind (run row22827Orientation.signs 20 0xb3752153543164902130321064b9b3a9b096b175218421539143a38273824382a082735143903280) = box22827_13_gram0_run0 :=
  box22827_13_gram0_run0_eq

private def box22827_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram0_run0 0 0 6 10 (97543325541289) false).map Grid.toRows)
private def box22827_13_gram0_left : Option (Grid 12) := box22827_13_gram0_leftRows.map Grid.ofRows
private theorem box22827_13_gram0_left_eq : splitChild? row22827Orientation.signs box22827_13_gram0_run0 0 0 6 10 (97543325541289) false = box22827_13_gram0_left := by decide +kernel

private def box22827_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram0_run0 0 0 6 10 (97543325541289) true).map Grid.toRows)
private def box22827_13_gram0_right : Option (Grid 12) := box22827_13_gram0_rightRows.map Grid.ofRows
private theorem box22827_13_gram0_right_eq : splitChild? row22827Orientation.signs box22827_13_gram0_run0 0 0 6 10 (97543325541289) true = box22827_13_gram0_right := by decide +kernel

private def box22827_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram0_left.bind (run row22827Orientation.signs 22 0x50212130321021533210213032102153a1823210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box22827_13_gram1_run0 : Option (Grid 12) := box22827_13_gram1_run0Rows.map Grid.ofRows
private theorem box22827_13_gram1_run0_eq : (box22827_13_gram0_left.bind (run row22827Orientation.signs 22 0x50212130321021533210213032102153a1823210215321303210215321303210215321303210215321303210)) = box22827_13_gram1_run0 := by decide +kernel

private theorem box22827_13_gram1_run : box22827_13_gram0_left.bind (run row22827Orientation.signs 22 0x50212130321021533210213032102153a1823210215321303210215321303210215321303210215321303210) = box22827_13_gram1_run0 :=
  box22827_13_gram1_run0_eq

private def box22827_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram1_run0 0 0 4 6 (-64557615106194) false).map Grid.toRows)
private def box22827_13_gram1_left : Option (Grid 12) := box22827_13_gram1_leftRows.map Grid.ofRows
private theorem box22827_13_gram1_left_eq : splitChild? row22827Orientation.signs box22827_13_gram1_run0 0 0 4 6 (-64557615106194) false = box22827_13_gram1_left := by decide +kernel

private def box22827_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram1_run0 0 0 4 6 (-64557615106194) true).map Grid.toRows)
private def box22827_13_gram1_right : Option (Grid 12) := box22827_13_gram1_rightRows.map Grid.ofRows
private theorem box22827_13_gram1_right_eq : splitChild? row22827Orientation.signs box22827_13_gram1_run0 0 0 4 6 (-64557615106194) true = box22827_13_gram1_right := by decide +kernel

private def box22827_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram1_left.bind (run row22827Orientation.signs 1 0x6184))).map Grid.toRows)
private def box22827_13_gram2_run0 : Option (Grid 12) := box22827_13_gram2_run0Rows.map Grid.ofRows
private theorem box22827_13_gram2_run0_eq : (box22827_13_gram1_left.bind (run row22827Orientation.signs 1 0x6184)) = box22827_13_gram2_run0 := by decide +kernel

private theorem box22827_13_gram2_run : box22827_13_gram1_left.bind (run row22827Orientation.signs 1 0x6184) = box22827_13_gram2_run0 :=
  box22827_13_gram2_run0_eq

private def box22827_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram2_run0 0 0 6 10 (63709848747445) false).map Grid.toRows)
private def box22827_13_gram2_left : Option (Grid 12) := box22827_13_gram2_leftRows.map Grid.ofRows
private theorem box22827_13_gram2_left_eq : splitChild? row22827Orientation.signs box22827_13_gram2_run0 0 0 6 10 (63709848747445) false = box22827_13_gram2_left := by decide +kernel

private def box22827_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram2_run0 0 0 6 10 (63709848747445) true).map Grid.toRows)
private def box22827_13_gram2_right : Option (Grid 12) := box22827_13_gram2_rightRows.map Grid.ofRows
private theorem box22827_13_gram2_right_eq : splitChild? row22827Orientation.signs box22827_13_gram2_run0 0 0 6 10 (63709848747445) true = box22827_13_gram2_right := by decide +kernel

private def box22827_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram2_left.bind (run row22827Orientation.signs 1 0xb8a6))).map Grid.toRows)
private def box22827_13_gram3_run0 : Option (Grid 12) := box22827_13_gram3_run0Rows.map Grid.ofRows
private theorem box22827_13_gram3_run0_eq : (box22827_13_gram2_left.bind (run row22827Orientation.signs 1 0xb8a6)) = box22827_13_gram3_run0 := by decide +kernel

private theorem box22827_13_gram3_run : box22827_13_gram2_left.bind (run row22827Orientation.signs 1 0xb8a6) = box22827_13_gram3_run0 :=
  box22827_13_gram3_run0_eq

def box22827_13_gram3 : Tree 12 := .close 1 0xb8a6
private theorem box22827_13_gram3_checked : box22827_13_gram3.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box22827_13_gram3_run (by decide +kernel)

private def box22827_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram2_right.bind (run row22827Orientation.signs 2 0x63a8b8a6))).map Grid.toRows)
private def box22827_13_gram4_run0 : Option (Grid 12) := box22827_13_gram4_run0Rows.map Grid.ofRows
private theorem box22827_13_gram4_run0_eq : (box22827_13_gram2_right.bind (run row22827Orientation.signs 2 0x63a8b8a6)) = box22827_13_gram4_run0 := by decide +kernel

private theorem box22827_13_gram4_run : box22827_13_gram2_right.bind (run row22827Orientation.signs 2 0x63a8b8a6) = box22827_13_gram4_run0 :=
  box22827_13_gram4_run0_eq

private def box22827_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram4_run0 0 0 4 6 (-81898236682490) false).map Grid.toRows)
private def box22827_13_gram4_left : Option (Grid 12) := box22827_13_gram4_leftRows.map Grid.ofRows
private theorem box22827_13_gram4_left_eq : splitChild? row22827Orientation.signs box22827_13_gram4_run0 0 0 4 6 (-81898236682490) false = box22827_13_gram4_left := by decide +kernel

private def box22827_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram4_run0 0 0 4 6 (-81898236682490) true).map Grid.toRows)
private def box22827_13_gram4_right : Option (Grid 12) := box22827_13_gram4_rightRows.map Grid.ofRows
private theorem box22827_13_gram4_right_eq : splitChild? row22827Orientation.signs box22827_13_gram4_run0 0 0 4 6 (-81898236682490) true = box22827_13_gram4_right := by decide +kernel

private def box22827_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram4_left.bind (run row22827Orientation.signs 32 0x108585b480b48064b0548193546250628532b45132516541543154215321649043909860b4608460426021609840851042a785b680b64096b18661946094b084a27490648064b0516490426091404096b486b1866194609461849064))).map Grid.toRows)
private def box22827_13_gram5_run0 : Option (Grid 12) := box22827_13_gram5_run0Rows.map Grid.ofRows
private theorem box22827_13_gram5_run0_eq : (box22827_13_gram4_left.bind (run row22827Orientation.signs 32 0x108585b480b48064b0548193546250628532b45132516541543154215321649043909860b4608460426021609840851042a785b680b64096b18661946094b084a27490648064b0516490426091404096b486b1866194609461849064)) = box22827_13_gram5_run0 := by decide +kernel

private def box22827_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram5_run0.bind (run row22827Orientation.signs 14 0x108585b480b48064b0548193546250628532b4513251654154315421))).map Grid.toRows)
private def box22827_13_gram5_run32 : Option (Grid 12) := box22827_13_gram5_run32Rows.map Grid.ofRows
private theorem box22827_13_gram5_run32_eq : (box22827_13_gram5_run0.bind (run row22827Orientation.signs 14 0x108585b480b48064b0548193546250628532b4513251654154315421)) = box22827_13_gram5_run32 := by decide +kernel

private theorem box22827_13_gram5_run : box22827_13_gram4_left.bind (run row22827Orientation.signs 46 0x108585b480b48064b0548193546250628532b45132516541543154215321649043909860b4608460426021609840851042a785b680b64096b18661946094b084a27490648064b0516490426091404096b486b1866194609461849064) = box22827_13_gram5_run32 :=
  run_from_eq row22827Orientation.signs 32 14 0x108585b480b48064b0548193546250628532b45132516541543154215321649043909860b4608460426021609840851042a785b680b64096b18661946094b084a27490648064b0516490426091404096b486b1866194609461849064 box22827_13_gram5_run0_eq (box22827_13_gram5_run32_eq)

def box22827_13_gram5 : Tree 12 := .close 46 0x108585b480b48064b0548193546250628532b45132516541543154215321649043909860b4608460426021609840851042a785b680b64096b18661946094b084a27490648064b0516490426091404096b486b1866194609461849064
private theorem box22827_13_gram5_checked : box22827_13_gram5.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box22827_13_gram5_run (by decide +kernel)

private def box22827_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram4_right.bind (run row22827Orientation.signs 4 0x98ba6194a9648064))).map Grid.toRows)
private def box22827_13_gram6_run0 : Option (Grid 12) := box22827_13_gram6_run0Rows.map Grid.ofRows
private theorem box22827_13_gram6_run0_eq : (box22827_13_gram4_right.bind (run row22827Orientation.signs 4 0x98ba6194a9648064)) = box22827_13_gram6_run0 := by decide +kernel

private theorem box22827_13_gram6_run : box22827_13_gram4_right.bind (run row22827Orientation.signs 4 0x98ba6194a9648064) = box22827_13_gram6_run0 :=
  box22827_13_gram6_run0_eq

private def box22827_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram6_run0 0 0 6 10 (80626587144367) false).map Grid.toRows)
private def box22827_13_gram6_left : Option (Grid 12) := box22827_13_gram6_leftRows.map Grid.ofRows
private theorem box22827_13_gram6_left_eq : splitChild? row22827Orientation.signs box22827_13_gram6_run0 0 0 6 10 (80626587144367) false = box22827_13_gram6_left := by decide +kernel

private def box22827_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram6_run0 0 0 6 10 (80626587144367) true).map Grid.toRows)
private def box22827_13_gram6_right : Option (Grid 12) := box22827_13_gram6_rightRows.map Grid.ofRows
private theorem box22827_13_gram6_right_eq : splitChild? row22827Orientation.signs box22827_13_gram6_run0 0 0 6 10 (80626587144367) true = box22827_13_gram6_right := by decide +kernel

private def box22827_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram6_left.bind (run row22827Orientation.signs 32 0x8253321085b7538785b687b587a5859321537562a5b865b865a895b785b787a5218585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a3862185b3752153853275329541321073b963b985b72185b375853275325481851073b9b3a885b7a5b680b6b37591648193753250818761b051a3b973b9b3a885b7b986b1869186b375b17561946184716481937532876184baa3b973b9b0a985b698a6b4a691a6b986b486619461849864976498bab3a865b7b8a698a684a691a6a39676a4a964a164a064))).map Grid.toRows)
private def box22827_13_gram7_run0 : Option (Grid 12) := box22827_13_gram7_run0Rows.map Grid.ofRows
private theorem box22827_13_gram7_run0_eq : (box22827_13_gram6_left.bind (run row22827Orientation.signs 32 0x8253321085b7538785b687b587a5859321537562a5b865b865a895b785b787a5218585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a3862185b3752153853275329541321073b963b985b72185b375853275325481851073b9b3a885b7a5b680b6b37591648193753250818761b051a3b973b9b3a885b7b986b1869186b375b17561946184716481937532876184baa3b973b9b0a985b698a6b4a691a6b986b486619461849864976498bab3a865b7b8a698a684a691a6a39676a4a964a164a064)) = box22827_13_gram7_run0 := by decide +kernel

private def box22827_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram7_run0.bind (run row22827Orientation.signs 32 0x8253321085b7538785b687b587a5859321537562a5b865b865a895b785b787a5218585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a3862185b3752153853275329541321073b963b985b72185b375853275325481851073b9b3a885b7a5b680b6b37591648193753250818761b051a3b973b9b3a885b7b986b1869186b375b175))).map Grid.toRows)
private def box22827_13_gram7_run32 : Option (Grid 12) := box22827_13_gram7_run32Rows.map Grid.ofRows
private theorem box22827_13_gram7_run32_eq : (box22827_13_gram7_run0.bind (run row22827Orientation.signs 32 0x8253321085b7538785b687b587a5859321537562a5b865b865a895b785b787a5218585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a3862185b3752153853275329541321073b963b985b72185b375853275325481851073b9b3a885b7a5b680b6b37591648193753250818761b051a3b973b9b3a885b7b986b1869186b375b175)) = box22827_13_gram7_run32 := by decide +kernel

private def box22827_13_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram7_run32.bind (run row22827Orientation.signs 32 0x8253321085b7538785b687b587a5859321537562a5b865b865a895b785b787a5218585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a3862185b375215385327532))).map Grid.toRows)
private def box22827_13_gram7_run64 : Option (Grid 12) := box22827_13_gram7_run64Rows.map Grid.ofRows
private theorem box22827_13_gram7_run64_eq : (box22827_13_gram7_run32.bind (run row22827Orientation.signs 32 0x8253321085b7538785b687b587a5859321537562a5b865b865a895b785b787a5218585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a3862185b375215385327532)) = box22827_13_gram7_run64 := by decide +kernel

private def box22827_13_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram7_run64.bind (run row22827Orientation.signs 12 0x8253321085b7538785b687b587a5859321537562a5b865b8))).map Grid.toRows)
private def box22827_13_gram7_run96 : Option (Grid 12) := box22827_13_gram7_run96Rows.map Grid.ofRows
private theorem box22827_13_gram7_run96_eq : (box22827_13_gram7_run64.bind (run row22827Orientation.signs 12 0x8253321085b7538785b687b587a5859321537562a5b865b8)) = box22827_13_gram7_run96 := by decide +kernel

private theorem box22827_13_gram7_run : box22827_13_gram6_left.bind (run row22827Orientation.signs 108 0x8253321085b7538785b687b587a5859321537562a5b865b865a895b785b787a5218585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a3862185b3752153853275329541321073b963b985b72185b375853275325481851073b9b3a885b7a5b680b6b37591648193753250818761b051a3b973b9b3a885b7b986b1869186b375b17561946184716481937532876184baa3b973b9b0a985b698a6b4a691a6b986b486619461849864976498bab3a865b7b8a698a684a691a6a39676a4a964a164a064) = box22827_13_gram7_run96 :=
  run_from_eq row22827Orientation.signs 32 76 0x8253321085b7538785b687b587a5859321537562a5b865b865a895b785b787a5218585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a3862185b3752153853275329541321073b963b985b72185b375853275325481851073b9b3a885b7a5b680b6b37591648193753250818761b051a3b973b9b3a885b7b986b1869186b375b17561946184716481937532876184baa3b973b9b0a985b698a6b4a691a6b986b486619461849864976498bab3a865b7b8a698a684a691a6a39676a4a964a164a064 box22827_13_gram7_run0_eq (run_from_eq row22827Orientation.signs 32 44 0x8253321085b7538785b687b587a5859321537562a5b865b865a895b785b787a5218585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a3862185b3752153853275329541321073b963b985b72185b375853275325481851073b9b3a885b7a5b680b6b37591648193753250818761b051a3b973b9b3a885b7b986b1869186b375b175 box22827_13_gram7_run32_eq (run_from_eq row22827Orientation.signs 32 12 0x8253321085b7538785b687b587a5859321537562a5b865b865a895b785b787a5218585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a3862185b375215385327532 box22827_13_gram7_run64_eq (box22827_13_gram7_run96_eq)))

def box22827_13_gram7 : Tree 12 := .close 108 0x8253321085b7538785b687b587a5859321537562a5b865b865a895b785b787a5218585937532321073b9a5b8b3a895b785b7a3862185b3758593215375323210a5b973b963b9b3a895b785b7a3862185b3752153853275329541321073b963b985b72185b375853275325481851073b9b3a885b7a5b680b6b37591648193753250818761b051a3b973b9b3a885b7b986b1869186b375b17561946184716481937532876184baa3b973b9b0a985b698a6b4a691a6b986b486619461849864976498bab3a865b7b8a698a684a691a6a39676a4a964a164a064
private theorem box22827_13_gram7_checked : box22827_13_gram7.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box22827_13_gram7_run (by decide +kernel)

private def box22827_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram6_right.bind (run row22827Orientation.signs 19 0x63b863a8a3b6b375b89373b963b973b5b375753273b9b986b386976463a963a898a676a4a964))).map Grid.toRows)
private def box22827_13_gram8_run0 : Option (Grid 12) := box22827_13_gram8_run0Rows.map Grid.ofRows
private theorem box22827_13_gram8_run0_eq : (box22827_13_gram6_right.bind (run row22827Orientation.signs 19 0x63b863a8a3b6b375b89373b963b973b5b375753273b9b986b386976463a963a898a676a4a964)) = box22827_13_gram8_run0 := by decide +kernel

private theorem box22827_13_gram8_run : box22827_13_gram6_right.bind (run row22827Orientation.signs 19 0x63b863a8a3b6b375b89373b963b973b5b375753273b9b986b386976463a963a898a676a4a964) = box22827_13_gram8_run0 :=
  box22827_13_gram8_run0_eq

def box22827_13_gram8 : Tree 12 := .close 19 0x63b863a8a3b6b375b89373b963b973b5b375753273b9b986b386976463a963a898a676a4a964
private theorem box22827_13_gram8_checked : box22827_13_gram8.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box22827_13_gram8_run (by decide +kernel)

def box22827_13_gram6 : Tree 12 := .split 4 0x98ba6194a9648064 6 10 (80626587144367) box22827_13_gram7 box22827_13_gram8
private theorem box22827_13_gram6_checked : box22827_13_gram6.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box22827_13_gram6_run box22827_13_gram6_left_eq box22827_13_gram6_right_eq box22827_13_gram7_checked box22827_13_gram8_checked

def box22827_13_gram4 : Tree 12 := .split 2 0x63a8b8a6 4 6 (-81898236682490) box22827_13_gram5 box22827_13_gram6
private theorem box22827_13_gram4_checked : box22827_13_gram4.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box22827_13_gram4_run box22827_13_gram4_left_eq box22827_13_gram4_right_eq box22827_13_gram5_checked box22827_13_gram6_checked

def box22827_13_gram2 : Tree 12 := .split 1 0x6184 6 10 (63709848747445) box22827_13_gram3 box22827_13_gram4
private theorem box22827_13_gram2_checked : box22827_13_gram2.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box22827_13_gram2_run box22827_13_gram2_left_eq box22827_13_gram2_right_eq box22827_13_gram3_checked box22827_13_gram4_checked

private theorem box22827_13_gram9_run : box22827_13_gram1_right.bind (run row22827Orientation.signs 0 0x0) = box22827_13_gram1_right :=
  run_from_zero row22827Orientation.signs 0 box22827_13_gram1_right

private def box22827_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram1_right 0 0 6 10 (63709848747445) false).map Grid.toRows)
private def box22827_13_gram9_left : Option (Grid 12) := box22827_13_gram9_leftRows.map Grid.ofRows
private theorem box22827_13_gram9_left_eq : splitChild? row22827Orientation.signs box22827_13_gram1_right 0 0 6 10 (63709848747445) false = box22827_13_gram9_left := by decide +kernel

private def box22827_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram1_right 0 0 6 10 (63709848747445) true).map Grid.toRows)
private def box22827_13_gram9_right : Option (Grid 12) := box22827_13_gram9_rightRows.map Grid.ofRows
private theorem box22827_13_gram9_right_eq : splitChild? row22827Orientation.signs box22827_13_gram1_right 0 0 6 10 (63709848747445) true = box22827_13_gram9_right := by decide +kernel

private def box22827_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram9_left.bind (run row22827Orientation.signs 1 0xb8a6))).map Grid.toRows)
private def box22827_13_gram10_run0 : Option (Grid 12) := box22827_13_gram10_run0Rows.map Grid.ofRows
private theorem box22827_13_gram10_run0_eq : (box22827_13_gram9_left.bind (run row22827Orientation.signs 1 0xb8a6)) = box22827_13_gram10_run0 := by decide +kernel

private theorem box22827_13_gram10_run : box22827_13_gram9_left.bind (run row22827Orientation.signs 1 0xb8a6) = box22827_13_gram10_run0 :=
  box22827_13_gram10_run0_eq

def box22827_13_gram10 : Tree 12 := .close 1 0xb8a6
private theorem box22827_13_gram10_checked : box22827_13_gram10.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box22827_13_gram10_run (by decide +kernel)

private def box22827_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram9_right.bind (run row22827Orientation.signs 1 0xb8a6))).map Grid.toRows)
private def box22827_13_gram11_run0 : Option (Grid 12) := box22827_13_gram11_run0Rows.map Grid.ofRows
private theorem box22827_13_gram11_run0_eq : (box22827_13_gram9_right.bind (run row22827Orientation.signs 1 0xb8a6)) = box22827_13_gram11_run0 := by decide +kernel

private theorem box22827_13_gram11_run : box22827_13_gram9_right.bind (run row22827Orientation.signs 1 0xb8a6) = box22827_13_gram11_run0 :=
  box22827_13_gram11_run0_eq

private def box22827_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram11_run0 0 0 4 6 (-47216993529898) false).map Grid.toRows)
private def box22827_13_gram11_left : Option (Grid 12) := box22827_13_gram11_leftRows.map Grid.ofRows
private theorem box22827_13_gram11_left_eq : splitChild? row22827Orientation.signs box22827_13_gram11_run0 0 0 4 6 (-47216993529898) false = box22827_13_gram11_left := by decide +kernel

private def box22827_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram11_run0 0 0 4 6 (-47216993529898) true).map Grid.toRows)
private def box22827_13_gram11_right : Option (Grid 12) := box22827_13_gram11_rightRows.map Grid.ofRows
private theorem box22827_13_gram11_right_eq : splitChild? row22827Orientation.signs box22827_13_gram11_run0 0 0 4 6 (-47216993529898) true = box22827_13_gram11_right := by decide +kernel

private def box22827_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram11_left.bind (run row22827Orientation.signs 4 0x85b665b7b48676a4))).map Grid.toRows)
private def box22827_13_gram12_run0 : Option (Grid 12) := box22827_13_gram12_run0Rows.map Grid.ofRows
private theorem box22827_13_gram12_run0_eq : (box22827_13_gram11_left.bind (run row22827Orientation.signs 4 0x85b665b7b48676a4)) = box22827_13_gram12_run0 := by decide +kernel

private theorem box22827_13_gram12_run : box22827_13_gram11_left.bind (run row22827Orientation.signs 4 0x85b665b7b48676a4) = box22827_13_gram12_run0 :=
  box22827_13_gram12_run0_eq

private def box22827_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram12_run0 0 0 6 10 (80626587144367) false).map Grid.toRows)
private def box22827_13_gram12_left : Option (Grid 12) := box22827_13_gram12_leftRows.map Grid.ofRows
private theorem box22827_13_gram12_left_eq : splitChild? row22827Orientation.signs box22827_13_gram12_run0 0 0 6 10 (80626587144367) false = box22827_13_gram12_left := by decide +kernel

private def box22827_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram12_run0 0 0 6 10 (80626587144367) true).map Grid.toRows)
private def box22827_13_gram12_right : Option (Grid 12) := box22827_13_gram12_rightRows.map Grid.ofRows
private theorem box22827_13_gram12_right_eq : splitChild? row22827Orientation.signs box22827_13_gram12_run0 0 0 6 10 (80626587144367) true = box22827_13_gram12_right := by decide +kernel

private def box22827_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram12_left.bind (run row22827Orientation.signs 10 0x98a698baa974976484bab3a8b8a6b4a6427676a4))).map Grid.toRows)
private def box22827_13_gram13_run0 : Option (Grid 12) := box22827_13_gram13_run0Rows.map Grid.ofRows
private theorem box22827_13_gram13_run0_eq : (box22827_13_gram12_left.bind (run row22827Orientation.signs 10 0x98a698baa974976484bab3a8b8a6b4a6427676a4)) = box22827_13_gram13_run0 := by decide +kernel

private theorem box22827_13_gram13_run : box22827_13_gram12_left.bind (run row22827Orientation.signs 10 0x98a698baa974976484bab3a8b8a6b4a6427676a4) = box22827_13_gram13_run0 :=
  box22827_13_gram13_run0_eq

private def box22827_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram13_run0 0 0 4 6 (-55887304318046) false).map Grid.toRows)
private def box22827_13_gram13_left : Option (Grid 12) := box22827_13_gram13_leftRows.map Grid.ofRows
private theorem box22827_13_gram13_left_eq : splitChild? row22827Orientation.signs box22827_13_gram13_run0 0 0 4 6 (-55887304318046) false = box22827_13_gram13_left := by decide +kernel

private def box22827_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram13_run0 0 0 4 6 (-55887304318046) true).map Grid.toRows)
private def box22827_13_gram13_right : Option (Grid 12) := box22827_13_gram13_rightRows.map Grid.ofRows
private theorem box22827_13_gram13_right_eq : splitChild? row22827Orientation.signs box22827_13_gram13_run0 0 0 4 6 (-55887304318046) true = box22827_13_gram13_right := by decide +kernel

private def box22827_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram13_left.bind (run row22827Orientation.signs 32 0x803181b7b18780b687b5b1758593819360727532b051321073b9b0a9b39895b7b187b98691862185b375b175b7a4719470949184a9749864976487648264a06481939562857165718761406184ba73b9b39885b7b4a6b98676a4719461949184618498649764876492648064))).map Grid.toRows)
private def box22827_13_gram14_run0 : Option (Grid 12) := box22827_13_gram14_run0Rows.map Grid.ofRows
private theorem box22827_13_gram14_run0_eq : (box22827_13_gram13_left.bind (run row22827Orientation.signs 32 0x803181b7b18780b687b5b1758593819360727532b051321073b9b0a9b39895b7b187b98691862185b375b175b7a4719470949184a9749864976487648264a06481939562857165718761406184ba73b9b39885b7b4a6b98676a4719461949184618498649764876492648064)) = box22827_13_gram14_run0 := by decide +kernel

private def box22827_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram14_run0.bind (run row22827Orientation.signs 22 0x803181b7b18780b687b5b1758593819360727532b051321073b9b0a9b39895b7b187b98691862185b375b175))).map Grid.toRows)
private def box22827_13_gram14_run32 : Option (Grid 12) := box22827_13_gram14_run32Rows.map Grid.ofRows
private theorem box22827_13_gram14_run32_eq : (box22827_13_gram14_run0.bind (run row22827Orientation.signs 22 0x803181b7b18780b687b5b1758593819360727532b051321073b9b0a9b39895b7b187b98691862185b375b175)) = box22827_13_gram14_run32 := by decide +kernel

private theorem box22827_13_gram14_run : box22827_13_gram13_left.bind (run row22827Orientation.signs 54 0x803181b7b18780b687b5b1758593819360727532b051321073b9b0a9b39895b7b187b98691862185b375b175b7a4719470949184a9749864976487648264a06481939562857165718761406184ba73b9b39885b7b4a6b98676a4719461949184618498649764876492648064) = box22827_13_gram14_run32 :=
  run_from_eq row22827Orientation.signs 32 22 0x803181b7b18780b687b5b1758593819360727532b051321073b9b0a9b39895b7b187b98691862185b375b175b7a4719470949184a9749864976487648264a06481939562857165718761406184ba73b9b39885b7b4a6b98676a4719461949184618498649764876492648064 box22827_13_gram14_run0_eq (box22827_13_gram14_run32_eq)

def box22827_13_gram14 : Tree 12 := .close 54 0x803181b7b18780b687b5b1758593819360727532b051321073b9b0a9b39895b7b187b98691862185b375b175b7a4719470949184a9749864976487648264a06481939562857165718761406184ba73b9b39885b7b4a6b98676a4719461949184618498649764876492648064
private theorem box22827_13_gram14_checked : box22827_13_gram14.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box22827_13_gram14_run (by decide +kernel)

private def box22827_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram13_right.bind (run row22827Orientation.signs 17 0x8253538285b787b58532857185b7b7a47194918497648764826484bab4a6427676a4))).map Grid.toRows)
private def box22827_13_gram15_run0 : Option (Grid 12) := box22827_13_gram15_run0Rows.map Grid.ofRows
private theorem box22827_13_gram15_run0_eq : (box22827_13_gram13_right.bind (run row22827Orientation.signs 17 0x8253538285b787b58532857185b7b7a47194918497648764826484bab4a6427676a4)) = box22827_13_gram15_run0 := by decide +kernel

private theorem box22827_13_gram15_run : box22827_13_gram13_right.bind (run row22827Orientation.signs 17 0x8253538285b787b58532857185b7b7a47194918497648764826484bab4a6427676a4) = box22827_13_gram15_run0 :=
  box22827_13_gram15_run0_eq

def box22827_13_gram15 : Tree 12 := .close 17 0x8253538285b787b58532857185b7b7a47194918497648764826484bab4a6427676a4
private theorem box22827_13_gram15_checked : box22827_13_gram15.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box22827_13_gram15_run (by decide +kernel)

def box22827_13_gram13 : Tree 12 := .split 10 0x98a698baa974976484bab3a8b8a6b4a6427676a4 4 6 (-55887304318046) box22827_13_gram14 box22827_13_gram15
private theorem box22827_13_gram13_checked : box22827_13_gram13.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box22827_13_gram13_run box22827_13_gram13_left_eq box22827_13_gram13_right_eq box22827_13_gram14_checked box22827_13_gram15_checked

private def box22827_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram12_right.bind (run row22827Orientation.signs 13 0x956298a6b3869283953298ba63a963a898a6b2a692a676a4a964))).map Grid.toRows)
private def box22827_13_gram16_run0 : Option (Grid 12) := box22827_13_gram16_run0Rows.map Grid.ofRows
private theorem box22827_13_gram16_run0_eq : (box22827_13_gram12_right.bind (run row22827Orientation.signs 13 0x956298a6b3869283953298ba63a963a898a6b2a692a676a4a964)) = box22827_13_gram16_run0 := by decide +kernel

private theorem box22827_13_gram16_run : box22827_13_gram12_right.bind (run row22827Orientation.signs 13 0x956298a6b3869283953298ba63a963a898a6b2a692a676a4a964) = box22827_13_gram16_run0 :=
  box22827_13_gram16_run0_eq

private def box22827_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram16_run0 0 0 4 6 (-55887304318046) false).map Grid.toRows)
private def box22827_13_gram16_left : Option (Grid 12) := box22827_13_gram16_leftRows.map Grid.ofRows
private theorem box22827_13_gram16_left_eq : splitChild? row22827Orientation.signs box22827_13_gram16_run0 0 0 4 6 (-55887304318046) false = box22827_13_gram16_left := by decide +kernel

private def box22827_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram16_run0 0 0 4 6 (-55887304318046) true).map Grid.toRows)
private def box22827_13_gram16_right : Option (Grid 12) := box22827_13_gram16_rightRows.map Grid.ofRows
private theorem box22827_13_gram16_right_eq : splitChild? row22827Orientation.signs box22827_13_gram16_run0 0 0 4 6 (-55887304318046) true = box22827_13_gram16_right := by decide +kernel

private def box22827_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram16_left.bind (run row22827Orientation.signs 23 0x87b5b785b8938593753273b995b785b785b6b986b375b7a49864976487646572753284ba73b9b4a6b98676a49764))).map Grid.toRows)
private def box22827_13_gram17_run0 : Option (Grid 12) := box22827_13_gram17_run0Rows.map Grid.ofRows
private theorem box22827_13_gram17_run0_eq : (box22827_13_gram16_left.bind (run row22827Orientation.signs 23 0x87b5b785b8938593753273b995b785b785b6b986b375b7a49864976487646572753284ba73b9b4a6b98676a49764)) = box22827_13_gram17_run0 := by decide +kernel

private theorem box22827_13_gram17_run : box22827_13_gram16_left.bind (run row22827Orientation.signs 23 0x87b5b785b8938593753273b995b785b785b6b986b375b7a49864976487646572753284ba73b9b4a6b98676a49764) = box22827_13_gram17_run0 :=
  box22827_13_gram17_run0_eq

def box22827_13_gram17 : Tree 12 := .close 23 0x87b5b785b8938593753273b995b785b785b6b986b375b7a49864976487646572753284ba73b9b4a6b98676a49764
private theorem box22827_13_gram17_checked : box22827_13_gram17.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box22827_13_gram17_run (by decide +kernel)

private def box22827_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram16_right.bind (run row22827Orientation.signs 32 0xb283b273b2538253321085b753b7b38673b52185b375b89385938193215353827532321073b963b995b785b791b7b386b18673b52185b375b1757194618485938193753273b963b9b3a895b785b791b785b6b986a386b375b175b7a471949184986497648764826484ba73b963a965b7b4a6b986427676a46194a96498649764))).map Grid.toRows)
private def box22827_13_gram18_run0 : Option (Grid 12) := box22827_13_gram18_run0Rows.map Grid.ofRows
private theorem box22827_13_gram18_run0_eq : (box22827_13_gram16_right.bind (run row22827Orientation.signs 32 0xb283b273b2538253321085b753b7b38673b52185b375b89385938193215353827532321073b963b995b785b791b7b386b18673b52185b375b1757194618485938193753273b963b9b3a895b785b791b785b6b986a386b375b175b7a471949184986497648764826484ba73b963a965b7b4a6b986427676a46194a96498649764)) = box22827_13_gram18_run0 := by decide +kernel

private def box22827_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram18_run0.bind (run row22827Orientation.signs 32 0xb283b273b2538253321085b753b7b38673b52185b375b89385938193215353827532321073b963b995b785b791b7b386b18673b52185b375b175719461848593))).map Grid.toRows)
private def box22827_13_gram18_run32 : Option (Grid 12) := box22827_13_gram18_run32Rows.map Grid.ofRows
private theorem box22827_13_gram18_run32_eq : (box22827_13_gram18_run0.bind (run row22827Orientation.signs 32 0xb283b273b2538253321085b753b7b38673b52185b375b89385938193215353827532321073b963b995b785b791b7b386b18673b52185b375b175719461848593)) = box22827_13_gram18_run32 := by decide +kernel

private theorem box22827_13_gram18_run : box22827_13_gram16_right.bind (run row22827Orientation.signs 64 0xb283b273b2538253321085b753b7b38673b52185b375b89385938193215353827532321073b963b995b785b791b7b386b18673b52185b375b1757194618485938193753273b963b9b3a895b785b791b785b6b986a386b375b175b7a471949184986497648764826484ba73b963a965b7b4a6b986427676a46194a96498649764) = box22827_13_gram18_run32 :=
  run_from_eq row22827Orientation.signs 32 32 0xb283b273b2538253321085b753b7b38673b52185b375b89385938193215353827532321073b963b995b785b791b7b386b18673b52185b375b1757194618485938193753273b963b9b3a895b785b791b785b6b986a386b375b175b7a471949184986497648764826484ba73b963a965b7b4a6b986427676a46194a96498649764 box22827_13_gram18_run0_eq (box22827_13_gram18_run32_eq)

def box22827_13_gram18 : Tree 12 := .close 64 0xb283b273b2538253321085b753b7b38673b52185b375b89385938193215353827532321073b963b995b785b791b7b386b18673b52185b375b1757194618485938193753273b963b9b3a895b785b791b785b6b986a386b375b175b7a471949184986497648764826484ba73b963a965b7b4a6b986427676a46194a96498649764
private theorem box22827_13_gram18_checked : box22827_13_gram18.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box22827_13_gram18_run (by decide +kernel)

def box22827_13_gram16 : Tree 12 := .split 13 0x956298a6b3869283953298ba63a963a898a6b2a692a676a4a964 4 6 (-55887304318046) box22827_13_gram17 box22827_13_gram18
private theorem box22827_13_gram16_checked : box22827_13_gram16.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box22827_13_gram16_run box22827_13_gram16_left_eq box22827_13_gram16_right_eq box22827_13_gram17_checked box22827_13_gram18_checked

def box22827_13_gram12 : Tree 12 := .split 4 0x85b665b7b48676a4 6 10 (80626587144367) box22827_13_gram13 box22827_13_gram16
private theorem box22827_13_gram12_checked : box22827_13_gram12.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box22827_13_gram12_run box22827_13_gram12_left_eq box22827_13_gram12_right_eq box22827_13_gram13_checked box22827_13_gram16_checked

private def box22827_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram11_right.bind (run row22827Orientation.signs 4 0x85b665b776a49264))).map Grid.toRows)
private def box22827_13_gram19_run0 : Option (Grid 12) := box22827_13_gram19_run0Rows.map Grid.ofRows
private theorem box22827_13_gram19_run0_eq : (box22827_13_gram11_right.bind (run row22827Orientation.signs 4 0x85b665b776a49264)) = box22827_13_gram19_run0 := by decide +kernel

private theorem box22827_13_gram19_run : box22827_13_gram11_right.bind (run row22827Orientation.signs 4 0x85b665b776a49264) = box22827_13_gram19_run0 :=
  box22827_13_gram19_run0_eq

private def box22827_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram19_run0 0 0 6 10 (80626587144367) false).map Grid.toRows)
private def box22827_13_gram19_left : Option (Grid 12) := box22827_13_gram19_leftRows.map Grid.ofRows
private theorem box22827_13_gram19_left_eq : splitChild? row22827Orientation.signs box22827_13_gram19_run0 0 0 6 10 (80626587144367) false = box22827_13_gram19_left := by decide +kernel

private def box22827_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram19_run0 0 0 6 10 (80626587144367) true).map Grid.toRows)
private def box22827_13_gram19_right : Option (Grid 12) := box22827_13_gram19_rightRows.map Grid.ofRows
private theorem box22827_13_gram19_right_eq : splitChild? row22827Orientation.signs box22827_13_gram19_run0 0 0 6 10 (80626587144367) true = box22827_13_gram19_right := by decide +kernel

private def box22827_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram19_left.bind (run row22827Orientation.signs 10 0x851080328264806484bab8a6b4a6b486427676a4))).map Grid.toRows)
private def box22827_13_gram20_run0 : Option (Grid 12) := box22827_13_gram20_run0Rows.map Grid.ofRows
private theorem box22827_13_gram20_run0_eq : (box22827_13_gram19_left.bind (run row22827Orientation.signs 10 0x851080328264806484bab8a6b4a6b486427676a4)) = box22827_13_gram20_run0 := by decide +kernel

private theorem box22827_13_gram20_run : box22827_13_gram19_left.bind (run row22827Orientation.signs 10 0x851080328264806484bab8a6b4a6b486427676a4) = box22827_13_gram20_run0 :=
  box22827_13_gram20_run0_eq

private def box22827_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram20_run0 0 0 4 6 (-38546682741750) false).map Grid.toRows)
private def box22827_13_gram20_left : Option (Grid 12) := box22827_13_gram20_leftRows.map Grid.ofRows
private theorem box22827_13_gram20_left_eq : splitChild? row22827Orientation.signs box22827_13_gram20_run0 0 0 4 6 (-38546682741750) false = box22827_13_gram20_left := by decide +kernel

private def box22827_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram20_run0 0 0 4 6 (-38546682741750) true).map Grid.toRows)
private def box22827_13_gram20_right : Option (Grid 12) := box22827_13_gram20_rightRows.map Grid.ofRows
private theorem box22827_13_gram20_right_eq : splitChild? row22827Orientation.signs box22827_13_gram20_run0 0 0 4 6 (-38546682741750) true = box22827_13_gram20_right := by decide +kernel

private def box22827_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram20_left.bind (run row22827Orientation.signs 20 0x215321435382438243212130428787b5328582535382853285b7b7a48764826484bab4a6427676a4))).map Grid.toRows)
private def box22827_13_gram21_run0 : Option (Grid 12) := box22827_13_gram21_run0Rows.map Grid.ofRows
private theorem box22827_13_gram21_run0_eq : (box22827_13_gram20_left.bind (run row22827Orientation.signs 20 0x215321435382438243212130428787b5328582535382853285b7b7a48764826484bab4a6427676a4)) = box22827_13_gram21_run0 := by decide +kernel

private theorem box22827_13_gram21_run : box22827_13_gram20_left.bind (run row22827Orientation.signs 20 0x215321435382438243212130428787b5328582535382853285b7b7a48764826484bab4a6427676a4) = box22827_13_gram21_run0 :=
  box22827_13_gram21_run0_eq

def box22827_13_gram21 : Tree 12 := .close 20 0x215321435382438243212130428787b5328582535382853285b7b7a48764826484bab4a6427676a4
private theorem box22827_13_gram21_checked : box22827_13_gram21.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box22827_13_gram21_run (by decide +kernel)

private def box22827_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram20_right.bind (run row22827Orientation.signs 32 0x32b8b2873285b375b2538253738253827562853273b965b8b3a885b7b2a697648764a26482648532851084baa3b9b3a865b7b4a6a396427676a4a964826480646372))).map Grid.toRows)
private def box22827_13_gram22_run0 : Option (Grid 12) := box22827_13_gram22_run0Rows.map Grid.ofRows
private theorem box22827_13_gram22_run0_eq : (box22827_13_gram20_right.bind (run row22827Orientation.signs 32 0x32b8b2873285b375b2538253738253827562853273b965b8b3a885b7b2a697648764a26482648532851084baa3b9b3a865b7b4a6a396427676a4a964826480646372)) = box22827_13_gram22_run0 := by decide +kernel

private def box22827_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram22_run0.bind (run row22827Orientation.signs 1 0x32b8))).map Grid.toRows)
private def box22827_13_gram22_run32 : Option (Grid 12) := box22827_13_gram22_run32Rows.map Grid.ofRows
private theorem box22827_13_gram22_run32_eq : (box22827_13_gram22_run0.bind (run row22827Orientation.signs 1 0x32b8)) = box22827_13_gram22_run32 := by decide +kernel

private theorem box22827_13_gram22_run : box22827_13_gram20_right.bind (run row22827Orientation.signs 33 0x32b8b2873285b375b2538253738253827562853273b965b8b3a885b7b2a697648764a26482648532851084baa3b9b3a865b7b4a6a396427676a4a964826480646372) = box22827_13_gram22_run32 :=
  run_from_eq row22827Orientation.signs 32 1 0x32b8b2873285b375b2538253738253827562853273b965b8b3a885b7b2a697648764a26482648532851084baa3b9b3a865b7b4a6a396427676a4a964826480646372 box22827_13_gram22_run0_eq (box22827_13_gram22_run32_eq)

def box22827_13_gram22 : Tree 12 := .close 33 0x32b8b2873285b375b2538253738253827562853273b965b8b3a885b7b2a697648764a26482648532851084baa3b9b3a865b7b4a6a396427676a4a964826480646372
private theorem box22827_13_gram22_checked : box22827_13_gram22.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box22827_13_gram22_run (by decide +kernel)

def box22827_13_gram20 : Tree 12 := .split 10 0x851080328264806484bab8a6b4a6b486427676a4 4 6 (-38546682741750) box22827_13_gram21 box22827_13_gram22
private theorem box22827_13_gram20_checked : box22827_13_gram20.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box22827_13_gram20_run box22827_13_gram20_left_eq box22827_13_gram20_right_eq box22827_13_gram21_checked box22827_13_gram22_checked

private def box22827_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram19_right.bind (run row22827Orientation.signs 11 0x9562928384ba63a8b8a698a6b4a6b2a6b48698649832))).map Grid.toRows)
private def box22827_13_gram23_run0 : Option (Grid 12) := box22827_13_gram23_run0Rows.map Grid.ofRows
private theorem box22827_13_gram23_run0_eq : (box22827_13_gram19_right.bind (run row22827Orientation.signs 11 0x9562928384ba63a8b8a698a6b4a6b2a6b48698649832)) = box22827_13_gram23_run0 := by decide +kernel

private theorem box22827_13_gram23_run : box22827_13_gram19_right.bind (run row22827Orientation.signs 11 0x9562928384ba63a8b8a698a6b4a6b2a6b48698649832) = box22827_13_gram23_run0 :=
  box22827_13_gram23_run0_eq

private def box22827_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram23_run0 0 0 4 6 (-38546682741750) false).map Grid.toRows)
private def box22827_13_gram23_left : Option (Grid 12) := box22827_13_gram23_leftRows.map Grid.ofRows
private theorem box22827_13_gram23_left_eq : splitChild? row22827Orientation.signs box22827_13_gram23_run0 0 0 4 6 (-38546682741750) false = box22827_13_gram23_left := by decide +kernel

private def box22827_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram23_run0 0 0 4 6 (-38546682741750) true).map Grid.toRows)
private def box22827_13_gram23_right : Option (Grid 12) := box22827_13_gram23_rightRows.map Grid.ofRows
private theorem box22827_13_gram23_right_eq : splitChild? row22827Orientation.signs box22827_13_gram23_run0 0 0 4 6 (-38546682741750) true = box22827_13_gram23_right := by decide +kernel

private def box22827_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram23_left.bind (run row22827Orientation.signs 32 0x8253538285b787a57562a5b965a895b38532a5b9b38695b385939583953263a9b3a895b785b785b6a396b986b375b7a4a97498649764876492648264928384bab4a6427676a49864))).map Grid.toRows)
private def box22827_13_gram24_run0 : Option (Grid 12) := box22827_13_gram24_run0Rows.map Grid.ofRows
private theorem box22827_13_gram24_run0_eq : (box22827_13_gram23_left.bind (run row22827Orientation.signs 32 0x8253538285b787a57562a5b965a895b38532a5b9b38695b385939583953263a9b3a895b785b785b6a396b986b375b7a4a97498649764876492648264928384bab4a6427676a49864)) = box22827_13_gram24_run0 := by decide +kernel

private def box22827_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram24_run0.bind (run row22827Orientation.signs 4 0x8253538285b787a5))).map Grid.toRows)
private def box22827_13_gram24_run32 : Option (Grid 12) := box22827_13_gram24_run32Rows.map Grid.ofRows
private theorem box22827_13_gram24_run32_eq : (box22827_13_gram24_run0.bind (run row22827Orientation.signs 4 0x8253538285b787a5)) = box22827_13_gram24_run32 := by decide +kernel

private theorem box22827_13_gram24_run : box22827_13_gram23_left.bind (run row22827Orientation.signs 36 0x8253538285b787a57562a5b965a895b38532a5b9b38695b385939583953263a9b3a895b785b785b6a396b986b375b7a4a97498649764876492648264928384bab4a6427676a49864) = box22827_13_gram24_run32 :=
  run_from_eq row22827Orientation.signs 32 4 0x8253538285b787a57562a5b965a895b38532a5b9b38695b385939583953263a9b3a895b785b785b6a396b986b375b7a4a97498649764876492648264928384bab4a6427676a49864 box22827_13_gram24_run0_eq (box22827_13_gram24_run32_eq)

def box22827_13_gram24 : Tree 12 := .close 36 0x8253538285b787a57562a5b965a895b38532a5b9b38695b385939583953263a9b3a895b785b785b6a396b986b375b7a4a97498649764876492648264928384bab4a6427676a49864
private theorem box22827_13_gram24_checked : box22827_13_gram24.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box22827_13_gram24_run (by decide +kernel)

private def box22827_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram23_right.bind (run row22827Orientation.signs 32 0x42a942a7a2b692b6b2a6b986a2649283b25398b2b3825382b35242a7a2b692b6b296a296b98632b582649283b25353829832851085b7b2964296b986b386b3757394a9749864976487649264826480649283803284ba63a9b4a64396427676a4a9649864))).map Grid.toRows)
private def box22827_13_gram25_run0 : Option (Grid 12) := box22827_13_gram25_run0Rows.map Grid.ofRows
private theorem box22827_13_gram25_run0_eq : (box22827_13_gram23_right.bind (run row22827Orientation.signs 32 0x42a942a7a2b692b6b2a6b986a2649283b25398b2b3825382b35242a7a2b692b6b296a296b98632b582649283b25353829832851085b7b2964296b986b386b3757394a9749864976487649264826480649283803284ba63a9b4a64396427676a4a9649864)) = box22827_13_gram25_run0 := by decide +kernel

private def box22827_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram25_run0.bind (run row22827Orientation.signs 18 0x42a942a7a2b692b6b2a6b986a2649283b25398b2b3825382b35242a7a2b692b6b296a296))).map Grid.toRows)
private def box22827_13_gram25_run32 : Option (Grid 12) := box22827_13_gram25_run32Rows.map Grid.ofRows
private theorem box22827_13_gram25_run32_eq : (box22827_13_gram25_run0.bind (run row22827Orientation.signs 18 0x42a942a7a2b692b6b2a6b986a2649283b25398b2b3825382b35242a7a2b692b6b296a296)) = box22827_13_gram25_run32 := by decide +kernel

private theorem box22827_13_gram25_run : box22827_13_gram23_right.bind (run row22827Orientation.signs 50 0x42a942a7a2b692b6b2a6b986a2649283b25398b2b3825382b35242a7a2b692b6b296a296b98632b582649283b25353829832851085b7b2964296b986b386b3757394a9749864976487649264826480649283803284ba63a9b4a64396427676a4a9649864) = box22827_13_gram25_run32 :=
  run_from_eq row22827Orientation.signs 32 18 0x42a942a7a2b692b6b2a6b986a2649283b25398b2b3825382b35242a7a2b692b6b296a296b98632b582649283b25353829832851085b7b2964296b986b386b3757394a9749864976487649264826480649283803284ba63a9b4a64396427676a4a9649864 box22827_13_gram25_run0_eq (box22827_13_gram25_run32_eq)

def box22827_13_gram25 : Tree 12 := .close 50 0x42a942a7a2b692b6b2a6b986a2649283b25398b2b3825382b35242a7a2b692b6b296a296b98632b582649283b25353829832851085b7b2964296b986b386b3757394a9749864976487649264826480649283803284ba63a9b4a64396427676a4a9649864
private theorem box22827_13_gram25_checked : box22827_13_gram25.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box22827_13_gram25_run (by decide +kernel)

def box22827_13_gram23 : Tree 12 := .split 11 0x9562928384ba63a8b8a698a6b4a6b2a6b48698649832 4 6 (-38546682741750) box22827_13_gram24 box22827_13_gram25
private theorem box22827_13_gram23_checked : box22827_13_gram23.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box22827_13_gram23_run box22827_13_gram23_left_eq box22827_13_gram23_right_eq box22827_13_gram24_checked box22827_13_gram25_checked

def box22827_13_gram19 : Tree 12 := .split 4 0x85b665b776a49264 6 10 (80626587144367) box22827_13_gram20 box22827_13_gram23
private theorem box22827_13_gram19_checked : box22827_13_gram19.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box22827_13_gram19_run box22827_13_gram19_left_eq box22827_13_gram19_right_eq box22827_13_gram20_checked box22827_13_gram23_checked

def box22827_13_gram11 : Tree 12 := .split 1 0xb8a6 4 6 (-47216993529898) box22827_13_gram12 box22827_13_gram19
private theorem box22827_13_gram11_checked : box22827_13_gram11.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box22827_13_gram11_run box22827_13_gram11_left_eq box22827_13_gram11_right_eq box22827_13_gram12_checked box22827_13_gram19_checked

def box22827_13_gram9 : Tree 12 := .split 0 0x0 6 10 (63709848747445) box22827_13_gram10 box22827_13_gram11
private theorem box22827_13_gram9_checked : box22827_13_gram9.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box22827_13_gram9_run box22827_13_gram9_left_eq box22827_13_gram9_right_eq box22827_13_gram10_checked box22827_13_gram11_checked

def box22827_13_gram1 : Tree 12 := .split 22 0x50212130321021533210213032102153a1823210215321303210215321303210215321303210215321303210 4 6 (-64557615106194) box22827_13_gram2 box22827_13_gram9
private theorem box22827_13_gram1_checked : box22827_13_gram1.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box22827_13_gram1_run box22827_13_gram1_left_eq box22827_13_gram1_right_eq box22827_13_gram2_checked box22827_13_gram9_checked

private def box22827_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram0_right.bind (run row22827Orientation.signs 22 0xb253b2733210b38673b5b89321533210b3869863b8712130321063a9b0a963a8a0642153a062873221303210))).map Grid.toRows)
private def box22827_13_gram26_run0 : Option (Grid 12) := box22827_13_gram26_run0Rows.map Grid.ofRows
private theorem box22827_13_gram26_run0_eq : (box22827_13_gram0_right.bind (run row22827Orientation.signs 22 0xb253b2733210b38673b5b89321533210b3869863b8712130321063a9b0a963a8a0642153a062873221303210)) = box22827_13_gram26_run0 := by decide +kernel

private theorem box22827_13_gram26_run : box22827_13_gram0_right.bind (run row22827Orientation.signs 22 0xb253b2733210b38673b5b89321533210b3869863b8712130321063a9b0a963a8a0642153a062873221303210) = box22827_13_gram26_run0 :=
  box22827_13_gram26_run0_eq

private def box22827_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram26_run0 0 0 4 6 (-64557615106194) false).map Grid.toRows)
private def box22827_13_gram26_left : Option (Grid 12) := box22827_13_gram26_leftRows.map Grid.ofRows
private theorem box22827_13_gram26_left_eq : splitChild? row22827Orientation.signs box22827_13_gram26_run0 0 0 4 6 (-64557615106194) false = box22827_13_gram26_left := by decide +kernel

private def box22827_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram26_run0 0 0 4 6 (-64557615106194) true).map Grid.toRows)
private def box22827_13_gram26_right : Option (Grid 12) := box22827_13_gram26_rightRows.map Grid.ofRows
private theorem box22827_13_gram26_right_eq : splitChild? row22827Orientation.signs box22827_13_gram26_run0 0 0 4 6 (-64557615106194) true = box22827_13_gram26_right := by decide +kernel

private def box22827_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram26_left.bind (run row22827Orientation.signs 6 0x60bab0a9a0b6a064b062a640))).map Grid.toRows)
private def box22827_13_gram27_run0 : Option (Grid 12) := box22827_13_gram27_run0Rows.map Grid.ofRows
private theorem box22827_13_gram27_run0_eq : (box22827_13_gram26_left.bind (run row22827Orientation.signs 6 0x60bab0a9a0b6a064b062a640)) = box22827_13_gram27_run0 := by decide +kernel

private theorem box22827_13_gram27_run : box22827_13_gram26_left.bind (run row22827Orientation.signs 6 0x60bab0a9a0b6a064b062a640) = box22827_13_gram27_run0 :=
  box22827_13_gram27_run0_eq

def box22827_13_gram27 : Tree 12 := .close 6 0x60bab0a9a0b6a064b062a640
private theorem box22827_13_gram27_checked : box22827_13_gram27.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box22827_13_gram27_run (by decide +kernel)

private def box22827_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram26_right.bind (run row22827Orientation.signs 32 0xa0b62185a6748564b253215365b273b2b0627632321085b621858564b253215365b273b2321085b621858564b253215365b2321085b6b253215365b2321021858564b253215332102185b0a985b6a064215365b2))).map Grid.toRows)
private def box22827_13_gram28_run0 : Option (Grid 12) := box22827_13_gram28_run0Rows.map Grid.ofRows
private theorem box22827_13_gram28_run0_eq : (box22827_13_gram26_right.bind (run row22827Orientation.signs 32 0xa0b62185a6748564b253215365b273b2b0627632321085b621858564b253215365b273b2321085b621858564b253215365b2321085b6b253215365b2321021858564b253215332102185b0a985b6a064215365b2)) = box22827_13_gram28_run0 := by decide +kernel

private def box22827_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram28_run0.bind (run row22827Orientation.signs 10 0xa0b62185a6748564b253215365b273b2b0627632))).map Grid.toRows)
private def box22827_13_gram28_run32 : Option (Grid 12) := box22827_13_gram28_run32Rows.map Grid.ofRows
private theorem box22827_13_gram28_run32_eq : (box22827_13_gram28_run0.bind (run row22827Orientation.signs 10 0xa0b62185a6748564b253215365b273b2b0627632)) = box22827_13_gram28_run32 := by decide +kernel

private theorem box22827_13_gram28_run : box22827_13_gram26_right.bind (run row22827Orientation.signs 42 0xa0b62185a6748564b253215365b273b2b0627632321085b621858564b253215365b273b2321085b621858564b253215365b2321085b6b253215365b2321021858564b253215332102185b0a985b6a064215365b2) = box22827_13_gram28_run32 :=
  run_from_eq row22827Orientation.signs 32 10 0xa0b62185a6748564b253215365b273b2b0627632321085b621858564b253215365b273b2321085b621858564b253215365b2321085b6b253215365b2321021858564b253215332102185b0a985b6a064215365b2 box22827_13_gram28_run0_eq (box22827_13_gram28_run32_eq)

private def box22827_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram28_run32 0 0 6 10 (124808614748802) false).map Grid.toRows)
private def box22827_13_gram28_left : Option (Grid 12) := box22827_13_gram28_leftRows.map Grid.ofRows
private theorem box22827_13_gram28_left_eq : splitChild? row22827Orientation.signs box22827_13_gram28_run32 0 0 6 10 (124808614748802) false = box22827_13_gram28_left := by decide +kernel

private def box22827_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_13_gram28_run32 0 0 6 10 (124808614748802) true).map Grid.toRows)
private def box22827_13_gram28_right : Option (Grid 12) := box22827_13_gram28_rightRows.map Grid.ofRows
private theorem box22827_13_gram28_right_eq : splitChild? row22827Orientation.signs box22827_13_gram28_run32 0 0 6 10 (124808614748802) true = box22827_13_gram28_right := by decide +kernel

private def box22827_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram28_left.bind (run row22827Orientation.signs 16 0x32a5a385a28532858253538285328510a5b685b680b650b6b8a6b0a6a3868032))).map Grid.toRows)
private def box22827_13_gram29_run0 : Option (Grid 12) := box22827_13_gram29_run0Rows.map Grid.ofRows
private theorem box22827_13_gram29_run0_eq : (box22827_13_gram28_left.bind (run row22827Orientation.signs 16 0x32a5a385a28532858253538285328510a5b685b680b650b6b8a6b0a6a3868032)) = box22827_13_gram29_run0 := by decide +kernel

private theorem box22827_13_gram29_run : box22827_13_gram28_left.bind (run row22827Orientation.signs 16 0x32a5a385a28532858253538285328510a5b685b680b650b6b8a6b0a6a3868032) = box22827_13_gram29_run0 :=
  box22827_13_gram29_run0_eq

def box22827_13_gram29 : Tree 12 := .close 16 0x32a5a385a28532858253538285328510a5b685b680b650b6b8a6b0a6a3868032
private theorem box22827_13_gram29_checked : box22827_13_gram29.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box22827_13_gram29_run (by decide +kernel)

private def box22827_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_13_gram28_right.bind (run row22827Orientation.signs 8 0xa0b6b0a6a674a064b062763264a03210))).map Grid.toRows)
private def box22827_13_gram30_run0 : Option (Grid 12) := box22827_13_gram30_run0Rows.map Grid.ofRows
private theorem box22827_13_gram30_run0_eq : (box22827_13_gram28_right.bind (run row22827Orientation.signs 8 0xa0b6b0a6a674a064b062763264a03210)) = box22827_13_gram30_run0 := by decide +kernel

private theorem box22827_13_gram30_run : box22827_13_gram28_right.bind (run row22827Orientation.signs 8 0xa0b6b0a6a674a064b062763264a03210) = box22827_13_gram30_run0 :=
  box22827_13_gram30_run0_eq

def box22827_13_gram30 : Tree 12 := .close 8 0xa0b6b0a6a674a064b062763264a03210
private theorem box22827_13_gram30_checked : box22827_13_gram30.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box22827_13_gram30_run (by decide +kernel)

def box22827_13_gram28 : Tree 12 := .split 42 0xa0b62185a6748564b253215365b273b2b0627632321085b621858564b253215365b273b2321085b621858564b253215365b2321085b6b253215365b2321021858564b253215332102185b0a985b6a064215365b2 6 10 (124808614748802) box22827_13_gram29 box22827_13_gram30
private theorem box22827_13_gram28_checked : box22827_13_gram28.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box22827_13_gram28_run box22827_13_gram28_left_eq box22827_13_gram28_right_eq box22827_13_gram29_checked box22827_13_gram30_checked

def box22827_13_gram26 : Tree 12 := .split 22 0xb253b2733210b38673b5b89321533210b3869863b8712130321063a9b0a963a8a0642153a062873221303210 4 6 (-64557615106194) box22827_13_gram27 box22827_13_gram28
private theorem box22827_13_gram26_checked : box22827_13_gram26.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box22827_13_gram26_run box22827_13_gram26_left_eq box22827_13_gram26_right_eq box22827_13_gram27_checked box22827_13_gram28_checked

def box22827_13_gram0 : Tree 12 := .split 20 0xb3752153543164902130321064b9b3a9b096b175218421539143a38273824382a082735143903280 6 10 (97543325541289) box22827_13_gram1 box22827_13_gram26
private theorem box22827_13_gram0_checked : box22827_13_gram0.checkToFrom row22827Orientation.signs (fun _ => false) box22827_13_start = true :=
  Tree.checkToFrom_split_eq box22827_13_gram0_run box22827_13_gram0_left_eq box22827_13_gram0_right_eq box22827_13_gram1_checked box22827_13_gram26_checked

def box22827_13 : CoherenceTree 12 := .box box22827_13_gram0

theorem box22827_13_checked : box22827_13.withAngles row22827Pattern row22827Orientation.signs row22827Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22827Pattern) (s := row22827Orientation.signs) (cuts := row22827Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box22827_13_gram0)
    box22827_13_start_eq box22827_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
