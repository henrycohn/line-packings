module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram216_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_0_gram220_run0 : Option (Grid 12) := box27686_0_gram220_run0Rows.map Grid.ofRows
private theorem box27686_0_gram220_run0_eq : (box27686_0_gram216_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_0_gram220_run0 := by decide +kernel

private theorem box27686_0_gram220_run : box27686_0_gram216_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_0_gram220_run0 :=
  box27686_0_gram220_run0_eq

private def box27686_0_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram220_run0 0 0 1 10 (180177260714721) false).map Grid.toRows)
private def box27686_0_gram220_left : Option (Grid 12) := box27686_0_gram220_leftRows.map Grid.ofRows
private theorem box27686_0_gram220_left_eq : splitChild? row27686Orientation.signs box27686_0_gram220_run0 0 0 1 10 (180177260714721) false = box27686_0_gram220_left := by decide +kernel

private def box27686_0_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram220_run0 0 0 1 10 (180177260714721) true).map Grid.toRows)
private def box27686_0_gram220_right : Option (Grid 12) := box27686_0_gram220_rightRows.map Grid.ofRows
private theorem box27686_0_gram220_right_eq : splitChild? row27686Orientation.signs box27686_0_gram220_run0 0 0 1 10 (180177260714721) true = box27686_0_gram220_right := by decide +kernel

private def box27686_0_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram220_left.bind (run row27686Orientation.signs 3 0x954175a1a931))).map Grid.toRows)
private def box27686_0_gram221_run0 : Option (Grid 12) := box27686_0_gram221_run0Rows.map Grid.ofRows
private theorem box27686_0_gram221_run0_eq : (box27686_0_gram220_left.bind (run row27686Orientation.signs 3 0x954175a1a931)) = box27686_0_gram221_run0 := by decide +kernel

private theorem box27686_0_gram221_run : box27686_0_gram220_left.bind (run row27686Orientation.signs 3 0x954175a1a931) = box27686_0_gram221_run0 :=
  box27686_0_gram221_run0_eq

private def box27686_0_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram221_run0 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram221_left : Option (Grid 12) := box27686_0_gram221_leftRows.map Grid.ofRows
private theorem box27686_0_gram221_left_eq : splitChild? row27686Orientation.signs box27686_0_gram221_run0 0 0 1 7 (-84995899205687) false = box27686_0_gram221_left := by decide +kernel

private def box27686_0_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram221_run0 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram221_right : Option (Grid 12) := box27686_0_gram221_rightRows.map Grid.ofRows
private theorem box27686_0_gram221_right_eq : splitChild? row27686Orientation.signs box27686_0_gram221_run0 0 0 1 7 (-84995899205687) true = box27686_0_gram221_right := by decide +kernel

private def box27686_0_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram221_left.bind (run row27686Orientation.signs 7 0x97419140983140319143a4714371))).map Grid.toRows)
private def box27686_0_gram222_run0 : Option (Grid 12) := box27686_0_gram222_run0Rows.map Grid.ofRows
private theorem box27686_0_gram222_run0_eq : (box27686_0_gram221_left.bind (run row27686Orientation.signs 7 0x97419140983140319143a4714371)) = box27686_0_gram222_run0 := by decide +kernel

private theorem box27686_0_gram222_run : box27686_0_gram221_left.bind (run row27686Orientation.signs 7 0x97419140983140319143a4714371) = box27686_0_gram222_run0 :=
  box27686_0_gram222_run0_eq

private def box27686_0_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram222_run0 0 0 3 7 (-2691797514579) false).map Grid.toRows)
private def box27686_0_gram222_left : Option (Grid 12) := box27686_0_gram222_leftRows.map Grid.ofRows
private theorem box27686_0_gram222_left_eq : splitChild? row27686Orientation.signs box27686_0_gram222_run0 0 0 3 7 (-2691797514579) false = box27686_0_gram222_left := by decide +kernel

private def box27686_0_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram222_run0 0 0 3 7 (-2691797514579) true).map Grid.toRows)
private def box27686_0_gram222_right : Option (Grid 12) := box27686_0_gram222_rightRows.map Grid.ofRows
private theorem box27686_0_gram222_right_eq : splitChild? row27686Orientation.signs box27686_0_gram222_run0 0 0 3 7 (-2691797514579) true = box27686_0_gram222_right := by decide +kernel

private def box27686_0_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram222_left.bind (run row27686Orientation.signs 23 0xb783b398b79487938493978398739840847184939871537140313270974087a375a380a3a0739143a37143717031))).map Grid.toRows)
private def box27686_0_gram223_run0 : Option (Grid 12) := box27686_0_gram223_run0Rows.map Grid.ofRows
private theorem box27686_0_gram223_run0_eq : (box27686_0_gram222_left.bind (run row27686Orientation.signs 23 0xb783b398b79487938493978398739840847184939871537140313270974087a375a380a3a0739143a37143717031)) = box27686_0_gram223_run0 := by decide +kernel

private theorem box27686_0_gram223_run : box27686_0_gram222_left.bind (run row27686Orientation.signs 23 0xb783b398b79487938493978398739840847184939871537140313270974087a375a380a3a0739143a37143717031) = box27686_0_gram223_run0 :=
  box27686_0_gram223_run0_eq

private def box27686_0_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram223_run0 0 0 1 10 (168279590526091) false).map Grid.toRows)
private def box27686_0_gram223_left : Option (Grid 12) := box27686_0_gram223_leftRows.map Grid.ofRows
private theorem box27686_0_gram223_left_eq : splitChild? row27686Orientation.signs box27686_0_gram223_run0 0 0 1 10 (168279590526091) false = box27686_0_gram223_left := by decide +kernel

private def box27686_0_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram223_run0 0 0 1 10 (168279590526091) true).map Grid.toRows)
private def box27686_0_gram223_right : Option (Grid 12) := box27686_0_gram223_rightRows.map Grid.ofRows
private theorem box27686_0_gram223_right_eq : splitChild? row27686Orientation.signs box27686_0_gram223_run0 0 0 1 10 (168279590526091) true = box27686_0_gram223_right := by decide +kernel

private def box27686_0_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram223_left.bind (run row27686Orientation.signs 6 0xb398b7949783987387a3a341))).map Grid.toRows)
private def box27686_0_gram224_run0 : Option (Grid 12) := box27686_0_gram224_run0Rows.map Grid.ofRows
private theorem box27686_0_gram224_run0_eq : (box27686_0_gram223_left.bind (run row27686Orientation.signs 6 0xb398b7949783987387a3a341)) = box27686_0_gram224_run0 := by decide +kernel

private theorem box27686_0_gram224_run : box27686_0_gram223_left.bind (run row27686Orientation.signs 6 0xb398b7949783987387a3a341) = box27686_0_gram224_run0 :=
  box27686_0_gram224_run0_eq

private def box27686_0_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram224_run0 0 0 1 7 (-96893569394316) false).map Grid.toRows)
private def box27686_0_gram224_left : Option (Grid 12) := box27686_0_gram224_leftRows.map Grid.ofRows
private theorem box27686_0_gram224_left_eq : splitChild? row27686Orientation.signs box27686_0_gram224_run0 0 0 1 7 (-96893569394316) false = box27686_0_gram224_left := by decide +kernel

private def box27686_0_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram224_run0 0 0 1 7 (-96893569394316) true).map Grid.toRows)
private def box27686_0_gram224_right : Option (Grid 12) := box27686_0_gram224_rightRows.map Grid.ofRows
private theorem box27686_0_gram224_right_eq : splitChild? row27686Orientation.signs box27686_0_gram224_run0 0 0 1 7 (-96893569394316) true = box27686_0_gram224_right := by decide +kernel

private def box27686_0_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram224_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b165b7a3b2a3b573ba32b732b781a621b398b19861a5b265b7948793b19397839873b573a27352739173217332709740b37587a3b78375a1a371537187417031))).map Grid.toRows)
private def box27686_0_gram225_run0 : Option (Grid 12) := box27686_0_gram225_run0Rows.map Grid.ofRows
private theorem box27686_0_gram225_run0_eq : (box27686_0_gram224_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b165b7a3b2a3b573ba32b732b781a621b398b19861a5b265b7948793b19397839873b573a27352739173217332709740b37587a3b78375a1a371537187417031)) = box27686_0_gram225_run0 := by decide +kernel

private def box27686_0_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram225_run0.bind (run row27686Orientation.signs 3 0x21b661a5b175))).map Grid.toRows)
private def box27686_0_gram225_run32 : Option (Grid 12) := box27686_0_gram225_run32Rows.map Grid.ofRows
private theorem box27686_0_gram225_run32_eq : (box27686_0_gram225_run0.bind (run row27686Orientation.signs 3 0x21b661a5b175)) = box27686_0_gram225_run32 := by decide +kernel

private theorem box27686_0_gram225_run : box27686_0_gram224_left.bind (run row27686Orientation.signs 35 0x21b661a5b175b165b7a3b2a3b573ba32b732b781a621b398b19861a5b265b7948793b19397839873b573a27352739173217332709740b37587a3b78375a1a371537187417031) = box27686_0_gram225_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x21b661a5b175b165b7a3b2a3b573ba32b732b781a621b398b19861a5b265b7948793b19397839873b573a27352739173217332709740b37587a3b78375a1a371537187417031 box27686_0_gram225_run0_eq (box27686_0_gram225_run32_eq)

def box27686_0_gram225 : Tree 12 := .close 35 0x21b661a5b175b165b7a3b2a3b573ba32b732b781a621b398b19861a5b265b7948793b19397839873b573a27352739173217332709740b37587a3b78375a1a371537187417031
private theorem box27686_0_gram225_checked : box27686_0_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram224_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram225_run (by decide +kernel)

private def box27686_0_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram224_right.bind (run row27686Orientation.signs 32 0xb562b532537132a0b2a8b398b26575a39873b573a27382735273ba325371a0518741a04150415031403132a09740b26587a38493b783b573a2735273a07375a1a4715471a3715371437187417031))).map Grid.toRows)
private def box27686_0_gram226_run0 : Option (Grid 12) := box27686_0_gram226_run0Rows.map Grid.ofRows
private theorem box27686_0_gram226_run0_eq : (box27686_0_gram224_right.bind (run row27686Orientation.signs 32 0xb562b532537132a0b2a8b398b26575a39873b573a27382735273ba325371a0518741a04150415031403132a09740b26587a38493b783b573a2735273a07375a1a4715471a3715371437187417031)) = box27686_0_gram226_run0 := by decide +kernel

private def box27686_0_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram226_run0.bind (run row27686Orientation.signs 7 0xb562b532537132a0b2a8b398b265))).map Grid.toRows)
private def box27686_0_gram226_run32 : Option (Grid 12) := box27686_0_gram226_run32Rows.map Grid.ofRows
private theorem box27686_0_gram226_run32_eq : (box27686_0_gram226_run0.bind (run row27686Orientation.signs 7 0xb562b532537132a0b2a8b398b265)) = box27686_0_gram226_run32 := by decide +kernel

private theorem box27686_0_gram226_run : box27686_0_gram224_right.bind (run row27686Orientation.signs 39 0xb562b532537132a0b2a8b398b26575a39873b573a27382735273ba325371a0518741a04150415031403132a09740b26587a38493b783b573a2735273a07375a1a4715471a3715371437187417031) = box27686_0_gram226_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb562b532537132a0b2a8b398b26575a39873b573a27382735273ba325371a0518741a04150415031403132a09740b26587a38493b783b573a2735273a07375a1a4715471a3715371437187417031 box27686_0_gram226_run0_eq (box27686_0_gram226_run32_eq)

def box27686_0_gram226 : Tree 12 := .close 39 0xb562b532537132a0b2a8b398b26575a39873b573a27382735273ba325371a0518741a04150415031403132a09740b26587a38493b783b573a2735273a07375a1a4715471a3715371437187417031
private theorem box27686_0_gram226_checked : box27686_0_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram224_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram226_run (by decide +kernel)

def box27686_0_gram224 : Tree 12 := .split 6 0xb398b7949783987387a3a341 1 7 (-96893569394316) box27686_0_gram225 box27686_0_gram226
private theorem box27686_0_gram224_checked : box27686_0_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram223_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram224_run box27686_0_gram224_left_eq box27686_0_gram224_right_eq box27686_0_gram225_checked box27686_0_gram226_checked

private def box27686_0_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram223_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b7a2ba3232a0b7a8b398b2659873b573a2735273ba3232a0b398b265b79487a375a397839873a2735273a34132a0974087a3b573a27375a1a471a371a031))).map Grid.toRows)
private def box27686_0_gram227_run0 : Option (Grid 12) := box27686_0_gram227_run0Rows.map Grid.ofRows
private theorem box27686_0_gram227_run0_eq : (box27686_0_gram223_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b7a2ba3232a0b7a8b398b2659873b573a2735273ba3232a0b398b265b79487a375a397839873a2735273a34132a0974087a3b573a27375a1a471a371a031)) = box27686_0_gram227_run0 := by decide +kernel

private def box27686_0_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram227_run0.bind (run row27686Orientation.signs 3 0x52b6b2a3b573))).map Grid.toRows)
private def box27686_0_gram227_run32 : Option (Grid 12) := box27686_0_gram227_run32Rows.map Grid.ofRows
private theorem box27686_0_gram227_run32_eq : (box27686_0_gram227_run0.bind (run row27686Orientation.signs 3 0x52b6b2a3b573)) = box27686_0_gram227_run32 := by decide +kernel

private theorem box27686_0_gram227_run : box27686_0_gram223_right.bind (run row27686Orientation.signs 35 0x52b6b2a3b573a273b7a2ba3232a0b7a8b398b2659873b573a2735273ba3232a0b398b265b79487a375a397839873a2735273a34132a0974087a3b573a27375a1a471a371a031) = box27686_0_gram227_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b2a3b573a273b7a2ba3232a0b7a8b398b2659873b573a2735273ba3232a0b398b265b79487a375a397839873a2735273a34132a0974087a3b573a27375a1a471a371a031 box27686_0_gram227_run0_eq (box27686_0_gram227_run32_eq)

def box27686_0_gram227 : Tree 12 := .close 35 0x52b6b2a3b573a273b7a2ba3232a0b7a8b398b2659873b573a2735273ba3232a0b398b265b79487a375a397839873a2735273a34132a0974087a3b573a27375a1a471a371a031
private theorem box27686_0_gram227_checked : box27686_0_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram223_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram227_run (by decide +kernel)

def box27686_0_gram223 : Tree 12 := .split 23 0xb783b398b79487938493978398739840847184939871537140313270974087a375a380a3a0739143a37143717031 1 10 (168279590526091) box27686_0_gram224 box27686_0_gram227
private theorem box27686_0_gram223_checked : box27686_0_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram222_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram223_run box27686_0_gram223_left_eq box27686_0_gram223_right_eq box27686_0_gram224_checked box27686_0_gram227_checked

private def box27686_0_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram222_right.bind (run row27686Orientation.signs 3 0x327050737031))).map Grid.toRows)
private def box27686_0_gram228_run0 : Option (Grid 12) := box27686_0_gram228_run0Rows.map Grid.ofRows
private theorem box27686_0_gram228_run0_eq : (box27686_0_gram222_right.bind (run row27686Orientation.signs 3 0x327050737031)) = box27686_0_gram228_run0 := by decide +kernel

private theorem box27686_0_gram228_run : box27686_0_gram222_right.bind (run row27686Orientation.signs 3 0x327050737031) = box27686_0_gram228_run0 :=
  box27686_0_gram228_run0_eq

private def box27686_0_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram228_run0 0 0 1 10 (168279590526091) false).map Grid.toRows)
private def box27686_0_gram228_left : Option (Grid 12) := box27686_0_gram228_leftRows.map Grid.ofRows
private theorem box27686_0_gram228_left_eq : splitChild? row27686Orientation.signs box27686_0_gram228_run0 0 0 1 10 (168279590526091) false = box27686_0_gram228_left := by decide +kernel

private def box27686_0_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram228_run0 0 0 1 10 (168279590526091) true).map Grid.toRows)
private def box27686_0_gram228_right : Option (Grid 12) := box27686_0_gram228_rightRows.map Grid.ofRows
private theorem box27686_0_gram228_right_eq : splitChild? row27686Orientation.signs box27686_0_gram228_run0 0 0 1 10 (168279590526091) true = box27686_0_gram228_right := by decide +kernel

private def box27686_0_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram228_left.bind (run row27686Orientation.signs 21 0x98408493a2735273847132a098408493a2738073a341a04132a084a787a3a27387a175a1a471a051a341))).map Grid.toRows)
private def box27686_0_gram229_run0 : Option (Grid 12) := box27686_0_gram229_run0Rows.map Grid.ofRows
private theorem box27686_0_gram229_run0_eq : (box27686_0_gram228_left.bind (run row27686Orientation.signs 21 0x98408493a2735273847132a098408493a2738073a341a04132a084a787a3a27387a175a1a471a051a341)) = box27686_0_gram229_run0 := by decide +kernel

private theorem box27686_0_gram229_run : box27686_0_gram228_left.bind (run row27686Orientation.signs 21 0x98408493a2735273847132a098408493a2738073a341a04132a084a787a3a27387a175a1a471a051a341) = box27686_0_gram229_run0 :=
  box27686_0_gram229_run0_eq

private def box27686_0_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram229_run0 0 0 1 7 (-96893569394316) false).map Grid.toRows)
private def box27686_0_gram229_left : Option (Grid 12) := box27686_0_gram229_leftRows.map Grid.ofRows
private theorem box27686_0_gram229_left_eq : splitChild? row27686Orientation.signs box27686_0_gram229_run0 0 0 1 7 (-96893569394316) false = box27686_0_gram229_left := by decide +kernel

private def box27686_0_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram229_run0 0 0 1 7 (-96893569394316) true).map Grid.toRows)
private def box27686_0_gram229_right : Option (Grid 12) := box27686_0_gram229_rightRows.map Grid.ofRows
private theorem box27686_0_gram229_right_eq : splitChild? row27686Orientation.signs box27686_0_gram229_run0 0 0 1 7 (-96893569394316) true = box27686_0_gram229_right := by decide +kernel

private def box27686_0_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram229_left.bind (run row27686Orientation.signs 14 0x52b6b2a3b573b398b794b78397839873a273974087a38741703132a0))).map Grid.toRows)
private def box27686_0_gram230_run0 : Option (Grid 12) := box27686_0_gram230_run0Rows.map Grid.ofRows
private theorem box27686_0_gram230_run0_eq : (box27686_0_gram229_left.bind (run row27686Orientation.signs 14 0x52b6b2a3b573b398b794b78397839873a273974087a38741703132a0)) = box27686_0_gram230_run0 := by decide +kernel

private theorem box27686_0_gram230_run : box27686_0_gram229_left.bind (run row27686Orientation.signs 14 0x52b6b2a3b573b398b794b78397839873a273974087a38741703132a0) = box27686_0_gram230_run0 :=
  box27686_0_gram230_run0_eq

def box27686_0_gram230 : Tree 12 := .close 14 0x52b6b2a3b573b398b794b78397839873a273974087a38741703132a0
private theorem box27686_0_gram230_checked : box27686_0_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram229_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram230_run (by decide +kernel)

private def box27686_0_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram229_right.bind (run row27686Orientation.signs 32 0x706276916091914096b861a598739173a6218621974061a587a390839873a2738273817321738073a653635253718741a34180414031327097406320a67587a384935273605275a1a471a37153714371703132a0))).map Grid.toRows)
private def box27686_0_gram231_run0 : Option (Grid 12) := box27686_0_gram231_run0Rows.map Grid.ofRows
private theorem box27686_0_gram231_run0_eq : (box27686_0_gram229_right.bind (run row27686Orientation.signs 32 0x706276916091914096b861a598739173a6218621974061a587a390839873a2738273817321738073a653635253718741a34180414031327097406320a67587a384935273605275a1a471a37153714371703132a0)) = box27686_0_gram231_run0 := by decide +kernel

private def box27686_0_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram231_run0.bind (run row27686Orientation.signs 10 0x706276916091914096b861a598739173a6218621))).map Grid.toRows)
private def box27686_0_gram231_run32 : Option (Grid 12) := box27686_0_gram231_run32Rows.map Grid.ofRows
private theorem box27686_0_gram231_run32_eq : (box27686_0_gram231_run0.bind (run row27686Orientation.signs 10 0x706276916091914096b861a598739173a6218621)) = box27686_0_gram231_run32 := by decide +kernel

private theorem box27686_0_gram231_run : box27686_0_gram229_right.bind (run row27686Orientation.signs 42 0x706276916091914096b861a598739173a6218621974061a587a390839873a2738273817321738073a653635253718741a34180414031327097406320a67587a384935273605275a1a471a37153714371703132a0) = box27686_0_gram231_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x706276916091914096b861a598739173a6218621974061a587a390839873a2738273817321738073a653635253718741a34180414031327097406320a67587a384935273605275a1a471a37153714371703132a0 box27686_0_gram231_run0_eq (box27686_0_gram231_run32_eq)

def box27686_0_gram231 : Tree 12 := .close 42 0x706276916091914096b861a598739173a6218621974061a587a390839873a2738273817321738073a653635253718741a34180414031327097406320a67587a384935273605275a1a471a37153714371703132a0
private theorem box27686_0_gram231_checked : box27686_0_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram229_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram231_run (by decide +kernel)

def box27686_0_gram229 : Tree 12 := .split 21 0x98408493a2735273847132a098408493a2738073a341a04132a084a787a3a27387a175a1a471a051a341 1 7 (-96893569394316) box27686_0_gram230 box27686_0_gram231
private theorem box27686_0_gram229_checked : box27686_0_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram228_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram229_run box27686_0_gram229_left_eq box27686_0_gram229_right_eq box27686_0_gram230_checked box27686_0_gram231_checked

private def box27686_0_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram228_right.bind (run row27686Orientation.signs 32 0xa09696a5a695a9659562605296a0a69060a996b8a651a621862196a086b996b861a5827352732173605282a1a651a621862196a092a032a061a592a390a3a273827352732173605282a1a62132a0a94061a590a398739573a27352732173a653635232a0a9409740632090a3a273527360525371a03132a0a9409840a67587a375a380a38493a983a27352738471a341a03132a084a787a375a3a273a471a051a341))).map Grid.toRows)
private def box27686_0_gram232_run0 : Option (Grid 12) := box27686_0_gram232_run0Rows.map Grid.ofRows
private theorem box27686_0_gram232_run0_eq : (box27686_0_gram228_right.bind (run row27686Orientation.signs 32 0xa09696a5a695a9659562605296a0a69060a996b8a651a621862196a086b996b861a5827352732173605282a1a651a621862196a092a032a061a592a390a3a273827352732173605282a1a62132a0a94061a590a398739573a27352732173a653635232a0a9409740632090a3a273527360525371a03132a0a9409840a67587a375a380a38493a983a27352738471a341a03132a084a787a375a3a273a471a051a341)) = box27686_0_gram232_run0 := by decide +kernel

private def box27686_0_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram232_run0.bind (run row27686Orientation.signs 32 0xa09696a5a695a9659562605296a0a69060a996b8a651a621862196a086b996b861a5827352732173605282a1a651a621862196a092a032a061a592a390a3a273827352732173605282a1a62132a0a94061a590a398739573a27352732173a6536352))).map Grid.toRows)
private def box27686_0_gram232_run32 : Option (Grid 12) := box27686_0_gram232_run32Rows.map Grid.ofRows
private theorem box27686_0_gram232_run32_eq : (box27686_0_gram232_run0.bind (run row27686Orientation.signs 32 0xa09696a5a695a9659562605296a0a69060a996b8a651a621862196a086b996b861a5827352732173605282a1a651a621862196a092a032a061a592a390a3a273827352732173605282a1a62132a0a94061a590a398739573a27352732173a6536352)) = box27686_0_gram232_run32 := by decide +kernel

private def box27686_0_gram232_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram232_run32.bind (run row27686Orientation.signs 17 0xa09696a5a695a9659562605296a0a69060a996b8a651a621862196a086b996b861a5))).map Grid.toRows)
private def box27686_0_gram232_run64 : Option (Grid 12) := box27686_0_gram232_run64Rows.map Grid.ofRows
private theorem box27686_0_gram232_run64_eq : (box27686_0_gram232_run32.bind (run row27686Orientation.signs 17 0xa09696a5a695a9659562605296a0a69060a996b8a651a621862196a086b996b861a5)) = box27686_0_gram232_run64 := by decide +kernel

private theorem box27686_0_gram232_run : box27686_0_gram228_right.bind (run row27686Orientation.signs 81 0xa09696a5a695a9659562605296a0a69060a996b8a651a621862196a086b996b861a5827352732173605282a1a651a621862196a092a032a061a592a390a3a273827352732173605282a1a62132a0a94061a590a398739573a27352732173a653635232a0a9409740632090a3a273527360525371a03132a0a9409840a67587a375a380a38493a983a27352738471a341a03132a084a787a375a3a273a471a051a341) = box27686_0_gram232_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0xa09696a5a695a9659562605296a0a69060a996b8a651a621862196a086b996b861a5827352732173605282a1a651a621862196a092a032a061a592a390a3a273827352732173605282a1a62132a0a94061a590a398739573a27352732173a653635232a0a9409740632090a3a273527360525371a03132a0a9409840a67587a375a380a38493a983a27352738471a341a03132a084a787a375a3a273a471a051a341 box27686_0_gram232_run0_eq (run_from_eq row27686Orientation.signs 32 17 0xa09696a5a695a9659562605296a0a69060a996b8a651a621862196a086b996b861a5827352732173605282a1a651a621862196a092a032a061a592a390a3a273827352732173605282a1a62132a0a94061a590a398739573a27352732173a6536352 box27686_0_gram232_run32_eq (box27686_0_gram232_run64_eq))

def box27686_0_gram232 : Tree 12 := .close 81 0xa09696a5a695a9659562605296a0a69060a996b8a651a621862196a086b996b861a5827352732173605282a1a651a621862196a092a032a061a592a390a3a273827352732173605282a1a62132a0a94061a590a398739573a27352732173a653635232a0a9409740632090a3a273527360525371a03132a0a9409840a67587a375a380a38493a983a27352738471a341a03132a084a787a375a3a273a471a051a341
private theorem box27686_0_gram232_checked : box27686_0_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram228_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram232_run (by decide +kernel)

def box27686_0_gram228 : Tree 12 := .split 3 0x327050737031 1 10 (168279590526091) box27686_0_gram229 box27686_0_gram232
private theorem box27686_0_gram228_checked : box27686_0_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram222_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram228_run box27686_0_gram228_left_eq box27686_0_gram228_right_eq box27686_0_gram229_checked box27686_0_gram232_checked

def box27686_0_gram222 : Tree 12 := .split 7 0x97419140983140319143a4714371 3 7 (-2691797514579) box27686_0_gram223 box27686_0_gram228
private theorem box27686_0_gram222_checked : box27686_0_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram221_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram222_run box27686_0_gram222_left_eq box27686_0_gram222_right_eq box27686_0_gram223_checked box27686_0_gram228_checked

private def box27686_0_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram221_right.bind (run row27686Orientation.signs 32 0x61a5a27352732173a6212130321061a5a2732173a6212130321021303210a273217361525041213032105273217321303210a67575a32173a341a03150314031213032102173914387a1a4715471a37153714371))).map Grid.toRows)
private def box27686_0_gram233_run0 : Option (Grid 12) := box27686_0_gram233_run0Rows.map Grid.ofRows
private theorem box27686_0_gram233_run0_eq : (box27686_0_gram221_right.bind (run row27686Orientation.signs 32 0x61a5a27352732173a6212130321061a5a2732173a6212130321021303210a273217361525041213032105273217321303210a67575a32173a341a03150314031213032102173914387a1a4715471a37153714371)) = box27686_0_gram233_run0 := by decide +kernel

private def box27686_0_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram233_run0.bind (run row27686Orientation.signs 10 0x61a5a27352732173a6212130321061a5a2732173))).map Grid.toRows)
private def box27686_0_gram233_run32 : Option (Grid 12) := box27686_0_gram233_run32Rows.map Grid.ofRows
private theorem box27686_0_gram233_run32_eq : (box27686_0_gram233_run0.bind (run row27686Orientation.signs 10 0x61a5a27352732173a6212130321061a5a2732173)) = box27686_0_gram233_run32 := by decide +kernel

private theorem box27686_0_gram233_run : box27686_0_gram221_right.bind (run row27686Orientation.signs 42 0x61a5a27352732173a6212130321061a5a2732173a6212130321021303210a273217361525041213032105273217321303210a67575a32173a341a03150314031213032102173914387a1a4715471a37153714371) = box27686_0_gram233_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x61a5a27352732173a6212130321061a5a2732173a6212130321021303210a273217361525041213032105273217321303210a67575a32173a341a03150314031213032102173914387a1a4715471a37153714371 box27686_0_gram233_run0_eq (box27686_0_gram233_run32_eq)

private def box27686_0_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram233_run32 0 0 3 7 (-2691797514579) false).map Grid.toRows)
private def box27686_0_gram233_left : Option (Grid 12) := box27686_0_gram233_leftRows.map Grid.ofRows
private theorem box27686_0_gram233_left_eq : splitChild? row27686Orientation.signs box27686_0_gram233_run32 0 0 3 7 (-2691797514579) false = box27686_0_gram233_left := by decide +kernel

private def box27686_0_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram233_run32 0 0 3 7 (-2691797514579) true).map Grid.toRows)
private def box27686_0_gram233_right : Option (Grid 12) := box27686_0_gram233_rightRows.map Grid.ofRows
private theorem box27686_0_gram233_right_eq : splitChild? row27686Orientation.signs box27686_0_gram233_run32 0 0 3 7 (-2691797514579) true = box27686_0_gram233_right := by decide +kernel

private def box27686_0_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram233_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b66375a953637296529671a65186217621a940984095402130321095b661a592a390a380a38493b573a273827352732173507376a2703282a1847154715371a6519741a03150314031a621a940984021309610321084a761a5b79487a375a380a3a983b783a2732173a073807391436052a37153714371a65197317031a62121303210))).map Grid.toRows)
private def box27686_0_gram234_run0 : Option (Grid 12) := box27686_0_gram234_run0Rows.map Grid.ofRows
private theorem box27686_0_gram234_run0_eq : (box27686_0_gram233_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b66375a953637296529671a65186217621a940984095402130321095b661a592a390a380a38493b573a273827352732173507376a2703282a1847154715371a6519741a03150314031a621a940984021309610321084a761a5b79487a375a380a3a983b783a2732173a073807391436052a37153714371a65197317031a62121303210)) = box27686_0_gram234_run0 := by decide +kernel

private def box27686_0_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram234_run0.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b66375a953637296529671a65186217621a940984095402130321095b661a592a390a380a38493b573a273827352732173507376a2703282a1847154715371a6519741))).map Grid.toRows)
private def box27686_0_gram234_run32 : Option (Grid 12) := box27686_0_gram234_run32Rows.map Grid.ofRows
private theorem box27686_0_gram234_run32_eq : (box27686_0_gram234_run0.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b66375a953637296529671a65186217621a940984095402130321095b661a592a390a380a38493b573a273827352732173507376a2703282a1847154715371a6519741)) = box27686_0_gram234_run32 := by decide +kernel

private def box27686_0_gram234_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram234_run32.bind (run row27686Orientation.signs 6 0x63a996b863b8b39898b66375))).map Grid.toRows)
private def box27686_0_gram234_run64 : Option (Grid 12) := box27686_0_gram234_run64Rows.map Grid.ofRows
private theorem box27686_0_gram234_run64_eq : (box27686_0_gram234_run32.bind (run row27686Orientation.signs 6 0x63a996b863b8b39898b66375)) = box27686_0_gram234_run64 := by decide +kernel

private theorem box27686_0_gram234_run : box27686_0_gram233_left.bind (run row27686Orientation.signs 70 0x63a996b863b8b39898b66375a953637296529671a65186217621a940984095402130321095b661a592a390a380a38493b573a273827352732173507376a2703282a1847154715371a6519741a03150314031a621a940984021309610321084a761a5b79487a375a380a3a983b783a2732173a073807391436052a37153714371a65197317031a62121303210) = box27686_0_gram234_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x63a996b863b8b39898b66375a953637296529671a65186217621a940984095402130321095b661a592a390a380a38493b573a273827352732173507376a2703282a1847154715371a6519741a03150314031a621a940984021309610321084a761a5b79487a375a380a3a983b783a2732173a073807391436052a37153714371a65197317031a62121303210 box27686_0_gram234_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x63a996b863b8b39898b66375a953637296529671a65186217621a940984095402130321095b661a592a390a380a38493b573a273827352732173507376a2703282a1847154715371a6519741 box27686_0_gram234_run32_eq (box27686_0_gram234_run64_eq))

def box27686_0_gram234 : Tree 12 := .close 70 0x63a996b863b8b39898b66375a953637296529671a65186217621a940984095402130321095b661a592a390a380a38493b573a273827352732173507376a2703282a1847154715371a6519741a03150314031a621a940984021309610321084a761a5b79487a375a380a3a983b783a2732173a073807391436052a37153714371a65197317031a62121303210
private theorem box27686_0_gram234_checked : box27686_0_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram233_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram234_run (by decide +kernel)

private def box27686_0_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram233_right.bind (run row27686Orientation.signs 32 0x76919671976197417631762161909160961063b996b8b39898b661a56094917490a3a6939753649295629652635260526471a6518621762192a0a940984021309610321086b963b9b39898b661a59574917497a392a390a3a983a2738273527321739562763280918261a651a6218621a9409840914021309610321086b998b661a592a390a3a983a273827321736072635260528261a6514231a62186217621a940984021309610321098b661a580a38493a27382735273217363726072605282a1a6516451a051a62186217621984021309610321061a5a2738273527321738073507376a26052703282a15471a651a6212130321084a761a587a375a3a27352732173a073a371a6517031a62121303210))).map Grid.toRows)
private def box27686_0_gram235_run0 : Option (Grid 12) := box27686_0_gram235_run0Rows.map Grid.ofRows
private theorem box27686_0_gram235_run0_eq : (box27686_0_gram233_right.bind (run row27686Orientation.signs 32 0x76919671976197417631762161909160961063b996b8b39898b661a56094917490a3a6939753649295629652635260526471a6518621762192a0a940984021309610321086b963b9b39898b661a59574917497a392a390a3a983a2738273527321739562763280918261a651a6218621a9409840914021309610321086b998b661a592a390a3a983a273827321736072635260528261a6514231a62186217621a940984021309610321098b661a580a38493a27382735273217363726072605282a1a6516451a051a62186217621984021309610321061a5a2738273527321738073507376a26052703282a15471a651a6212130321084a761a587a375a3a27352732173a073a371a6517031a62121303210)) = box27686_0_gram235_run0 := by decide +kernel

private def box27686_0_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram235_run0.bind (run row27686Orientation.signs 32 0x76919671976197417631762161909160961063b996b8b39898b661a56094917490a3a6939753649295629652635260526471a6518621762192a0a940984021309610321086b963b9b39898b661a59574917497a392a390a3a983a2738273527321739562763280918261a651a6218621a9409840914021309610321086b998b661a592a390a3a983a273827321736072635260528261a6514231a62186217621a940984021309610321098b661a580a38493a27382735273217363726072605282a1a6516451a051a6218621762198402130))).map Grid.toRows)
private def box27686_0_gram235_run32 : Option (Grid 12) := box27686_0_gram235_run32Rows.map Grid.ofRows
private theorem box27686_0_gram235_run32_eq : (box27686_0_gram235_run0.bind (run row27686Orientation.signs 32 0x76919671976197417631762161909160961063b996b8b39898b661a56094917490a3a6939753649295629652635260526471a6518621762192a0a940984021309610321086b963b9b39898b661a59574917497a392a390a3a983a2738273527321739562763280918261a651a6218621a9409840914021309610321086b998b661a592a390a3a983a273827321736072635260528261a6514231a62186217621a940984021309610321098b661a580a38493a27382735273217363726072605282a1a6516451a051a6218621762198402130)) = box27686_0_gram235_run32 := by decide +kernel

private def box27686_0_gram235_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram235_run32.bind (run row27686Orientation.signs 32 0x76919671976197417631762161909160961063b996b8b39898b661a56094917490a3a6939753649295629652635260526471a6518621762192a0a940984021309610321086b963b9b39898b661a59574917497a392a390a3a983a2738273527321739562763280918261a651a6218621a9409840914021309610321086b998b661a592a390a3a983a2738273217360726352))).map Grid.toRows)
private def box27686_0_gram235_run64 : Option (Grid 12) := box27686_0_gram235_run64Rows.map Grid.ofRows
private theorem box27686_0_gram235_run64_eq : (box27686_0_gram235_run32.bind (run row27686Orientation.signs 32 0x76919671976197417631762161909160961063b996b8b39898b661a56094917490a3a6939753649295629652635260526471a6518621762192a0a940984021309610321086b963b9b39898b661a59574917497a392a390a3a983a2738273527321739562763280918261a651a6218621a9409840914021309610321086b998b661a592a390a3a983a2738273217360726352)) = box27686_0_gram235_run64 := by decide +kernel

private def box27686_0_gram235_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram235_run64.bind (run row27686Orientation.signs 32 0x76919671976197417631762161909160961063b996b8b39898b661a56094917490a3a6939753649295629652635260526471a6518621762192a0a940984021309610321086b963b9b39898b661a595749174))).map Grid.toRows)
private def box27686_0_gram235_run96 : Option (Grid 12) := box27686_0_gram235_run96Rows.map Grid.ofRows
private theorem box27686_0_gram235_run96_eq : (box27686_0_gram235_run64.bind (run row27686Orientation.signs 32 0x76919671976197417631762161909160961063b996b8b39898b661a56094917490a3a6939753649295629652635260526471a6518621762192a0a940984021309610321086b963b9b39898b661a595749174)) = box27686_0_gram235_run96 := by decide +kernel

private def box27686_0_gram235_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram235_run96.bind (run row27686Orientation.signs 9 0x769196719761974176317621619091609610))).map Grid.toRows)
private def box27686_0_gram235_run128 : Option (Grid 12) := box27686_0_gram235_run128Rows.map Grid.ofRows
private theorem box27686_0_gram235_run128_eq : (box27686_0_gram235_run96.bind (run row27686Orientation.signs 9 0x769196719761974176317621619091609610)) = box27686_0_gram235_run128 := by decide +kernel

private theorem box27686_0_gram235_run : box27686_0_gram233_right.bind (run row27686Orientation.signs 137 0x76919671976197417631762161909160961063b996b8b39898b661a56094917490a3a6939753649295629652635260526471a6518621762192a0a940984021309610321086b963b9b39898b661a59574917497a392a390a3a983a2738273527321739562763280918261a651a6218621a9409840914021309610321086b998b661a592a390a3a983a273827321736072635260528261a6514231a62186217621a940984021309610321098b661a580a38493a27382735273217363726072605282a1a6516451a051a62186217621984021309610321061a5a2738273527321738073507376a26052703282a15471a651a6212130321084a761a587a375a3a27352732173a073a371a6517031a62121303210) = box27686_0_gram235_run128 :=
  run_from_eq row27686Orientation.signs 32 105 0x76919671976197417631762161909160961063b996b8b39898b661a56094917490a3a6939753649295629652635260526471a6518621762192a0a940984021309610321086b963b9b39898b661a59574917497a392a390a3a983a2738273527321739562763280918261a651a6218621a9409840914021309610321086b998b661a592a390a3a983a273827321736072635260528261a6514231a62186217621a940984021309610321098b661a580a38493a27382735273217363726072605282a1a6516451a051a62186217621984021309610321061a5a2738273527321738073507376a26052703282a15471a651a6212130321084a761a587a375a3a27352732173a073a371a6517031a62121303210 box27686_0_gram235_run0_eq (run_from_eq row27686Orientation.signs 32 73 0x76919671976197417631762161909160961063b996b8b39898b661a56094917490a3a6939753649295629652635260526471a6518621762192a0a940984021309610321086b963b9b39898b661a59574917497a392a390a3a983a2738273527321739562763280918261a651a6218621a9409840914021309610321086b998b661a592a390a3a983a273827321736072635260528261a6514231a62186217621a940984021309610321098b661a580a38493a27382735273217363726072605282a1a6516451a051a6218621762198402130 box27686_0_gram235_run32_eq (run_from_eq row27686Orientation.signs 32 41 0x76919671976197417631762161909160961063b996b8b39898b661a56094917490a3a6939753649295629652635260526471a6518621762192a0a940984021309610321086b963b9b39898b661a59574917497a392a390a3a983a2738273527321739562763280918261a651a6218621a9409840914021309610321086b998b661a592a390a3a983a2738273217360726352 box27686_0_gram235_run64_eq (run_from_eq row27686Orientation.signs 32 9 0x76919671976197417631762161909160961063b996b8b39898b661a56094917490a3a6939753649295629652635260526471a6518621762192a0a940984021309610321086b963b9b39898b661a595749174 box27686_0_gram235_run96_eq (box27686_0_gram235_run128_eq))))

def box27686_0_gram235 : Tree 12 := .close 137 0x76919671976197417631762161909160961063b996b8b39898b661a56094917490a3a6939753649295629652635260526471a6518621762192a0a940984021309610321086b963b9b39898b661a59574917497a392a390a3a983a2738273527321739562763280918261a651a6218621a9409840914021309610321086b998b661a592a390a3a983a273827321736072635260528261a6514231a62186217621a940984021309610321098b661a580a38493a27382735273217363726072605282a1a6516451a051a62186217621984021309610321061a5a2738273527321738073507376a26052703282a15471a651a6212130321084a761a587a375a3a27352732173a073a371a6517031a62121303210
private theorem box27686_0_gram235_checked : box27686_0_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram233_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram235_run (by decide +kernel)

def box27686_0_gram233 : Tree 12 := .split 42 0x61a5a27352732173a6212130321061a5a2732173a6212130321021303210a273217361525041213032105273217321303210a67575a32173a341a03150314031213032102173914387a1a4715471a37153714371 3 7 (-2691797514579) box27686_0_gram234 box27686_0_gram235
private theorem box27686_0_gram233_checked : box27686_0_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram221_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram233_run box27686_0_gram233_left_eq box27686_0_gram233_right_eq box27686_0_gram234_checked box27686_0_gram235_checked

def box27686_0_gram221 : Tree 12 := .split 3 0x954175a1a931 1 7 (-84995899205687) box27686_0_gram222 box27686_0_gram233
private theorem box27686_0_gram221_checked : box27686_0_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram220_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram221_run box27686_0_gram221_left_eq box27686_0_gram221_right_eq box27686_0_gram222_checked box27686_0_gram233_checked

private def box27686_0_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram220_right.bind (run row27686Orientation.signs 32 0x52b6b265b584b4938493b28385738273527385718471547132709810b375b794917497a387a375a380a38493a983b783a3714371a0317031a94081a371a387a173a182a1a451a351a931a031))).map Grid.toRows)
private def box27686_0_gram236_run0 : Option (Grid 12) := box27686_0_gram236_run0Rows.map Grid.ofRows
private theorem box27686_0_gram236_run0_eq : (box27686_0_gram220_right.bind (run row27686Orientation.signs 32 0x52b6b265b584b4938493b28385738273527385718471547132709810b375b794917497a387a375a380a38493a983b783a3714371a0317031a94081a371a387a173a182a1a451a351a931a031)) = box27686_0_gram236_run0 := by decide +kernel

private def box27686_0_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram236_run0.bind (run row27686Orientation.signs 6 0x52b6b265b584b4938493b283))).map Grid.toRows)
private def box27686_0_gram236_run32 : Option (Grid 12) := box27686_0_gram236_run32Rows.map Grid.ofRows
private theorem box27686_0_gram236_run32_eq : (box27686_0_gram236_run0.bind (run row27686Orientation.signs 6 0x52b6b265b584b4938493b283)) = box27686_0_gram236_run32 := by decide +kernel

private theorem box27686_0_gram236_run : box27686_0_gram220_right.bind (run row27686Orientation.signs 38 0x52b6b265b584b4938493b28385738273527385718471547132709810b375b794917497a387a375a380a38493a983b783a3714371a0317031a94081a371a387a173a182a1a451a351a931a031) = box27686_0_gram236_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b265b584b4938493b28385738273527385718471547132709810b375b794917497a387a375a380a38493a983b783a3714371a0317031a94081a371a387a173a182a1a451a351a931a031 box27686_0_gram236_run0_eq (box27686_0_gram236_run32_eq)

def box27686_0_gram236 : Tree 12 := .close 38 0x52b6b265b584b4938493b28385738273527385718471547132709810b375b794917497a387a375a380a38493a983b783a3714371a0317031a94081a371a387a173a182a1a451a351a931a031
private theorem box27686_0_gram236_checked : box27686_0_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram220_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram236_run (by decide +kernel)

def box27686_0_gram220 : Tree 12 := .split 3 0x923032707031 1 10 (180177260714721) box27686_0_gram221 box27686_0_gram236
theorem box27686_0_gram220_checked : box27686_0_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram216_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram220_run box27686_0_gram220_left_eq box27686_0_gram220_right_eq box27686_0_gram221_checked box27686_0_gram236_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
