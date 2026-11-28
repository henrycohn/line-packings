module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.Bounds

/-! # Gram checks for row 26365 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram1_right.bind (run row26365Orientation.signs 1 0x8462))).map Grid.toRows)
private def box26365_11_gram87_run0 : Option (Grid 12) := box26365_11_gram87_run0Rows.map Grid.ofRows
private theorem box26365_11_gram87_run0_eq : (box26365_11_gram1_right.bind (run row26365Orientation.signs 1 0x8462)) = box26365_11_gram87_run0 := by decide +kernel

private theorem box26365_11_gram87_run : box26365_11_gram1_right.bind (run row26365Orientation.signs 1 0x8462) = box26365_11_gram87_run0 :=
  box26365_11_gram87_run0_eq

private def box26365_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram87_run0 0 0 2 9 (-162539828117555) false).map Grid.toRows)
private def box26365_11_gram87_left : Option (Grid 12) := box26365_11_gram87_leftRows.map Grid.ofRows
private theorem box26365_11_gram87_left_eq : splitChild? row26365Orientation.signs box26365_11_gram87_run0 0 0 2 9 (-162539828117555) false = box26365_11_gram87_left := by decide +kernel

private def box26365_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram87_run0 0 0 2 9 (-162539828117555) true).map Grid.toRows)
private def box26365_11_gram87_right : Option (Grid 12) := box26365_11_gram87_rightRows.map Grid.ofRows
private theorem box26365_11_gram87_right_eq : splitChild? row26365Orientation.signs box26365_11_gram87_run0 0 0 2 9 (-162539828117555) true = box26365_11_gram87_right := by decide +kernel

private theorem box26365_11_gram88_run : box26365_11_gram87_left.bind (run row26365Orientation.signs 0 0x0) = box26365_11_gram87_left :=
  run_from_zero row26365Orientation.signs 0 box26365_11_gram87_left

private def box26365_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram87_left 0 0 2 4 (-68715418450049) false).map Grid.toRows)
private def box26365_11_gram88_left : Option (Grid 12) := box26365_11_gram88_leftRows.map Grid.ofRows
private theorem box26365_11_gram88_left_eq : splitChild? row26365Orientation.signs box26365_11_gram87_left 0 0 2 4 (-68715418450049) false = box26365_11_gram88_left := by decide +kernel

private def box26365_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram87_left 0 0 2 4 (-68715418450049) true).map Grid.toRows)
private def box26365_11_gram88_right : Option (Grid 12) := box26365_11_gram88_rightRows.map Grid.ofRows
private theorem box26365_11_gram88_right_eq : splitChild? row26365Orientation.signs box26365_11_gram87_left 0 0 2 4 (-68715418450049) true = box26365_11_gram88_right := by decide +kernel

private def box26365_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram88_left.bind (run row26365Orientation.signs 1 0x8462))).map Grid.toRows)
private def box26365_11_gram89_run0 : Option (Grid 12) := box26365_11_gram89_run0Rows.map Grid.ofRows
private theorem box26365_11_gram89_run0_eq : (box26365_11_gram88_left.bind (run row26365Orientation.signs 1 0x8462)) = box26365_11_gram89_run0 := by decide +kernel

private theorem box26365_11_gram89_run : box26365_11_gram88_left.bind (run row26365Orientation.signs 1 0x8462) = box26365_11_gram89_run0 :=
  box26365_11_gram89_run0_eq

private def box26365_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram89_run0 0 0 2 9 (-185380471069631) false).map Grid.toRows)
private def box26365_11_gram89_left : Option (Grid 12) := box26365_11_gram89_leftRows.map Grid.ofRows
private theorem box26365_11_gram89_left_eq : splitChild? row26365Orientation.signs box26365_11_gram89_run0 0 0 2 9 (-185380471069631) false = box26365_11_gram89_left := by decide +kernel

private def box26365_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram89_run0 0 0 2 9 (-185380471069631) true).map Grid.toRows)
private def box26365_11_gram89_right : Option (Grid 12) := box26365_11_gram89_rightRows.map Grid.ofRows
private theorem box26365_11_gram89_right_eq : splitChild? row26365Orientation.signs box26365_11_gram89_run0 0 0 2 9 (-185380471069631) true = box26365_11_gram89_right := by decide +kernel

private theorem box26365_11_gram90_run : box26365_11_gram89_left.bind (run row26365Orientation.signs 0 0x0) = box26365_11_gram89_left :=
  run_from_zero row26365Orientation.signs 0 box26365_11_gram89_left

private def box26365_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram89_left 0 0 2 4 (-88261083213693) false).map Grid.toRows)
private def box26365_11_gram90_left : Option (Grid 12) := box26365_11_gram90_leftRows.map Grid.ofRows
private theorem box26365_11_gram90_left_eq : splitChild? row26365Orientation.signs box26365_11_gram89_left 0 0 2 4 (-88261083213693) false = box26365_11_gram90_left := by decide +kernel

private def box26365_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram89_left 0 0 2 4 (-88261083213693) true).map Grid.toRows)
private def box26365_11_gram90_right : Option (Grid 12) := box26365_11_gram90_rightRows.map Grid.ofRows
private theorem box26365_11_gram90_right_eq : splitChild? row26365Orientation.signs box26365_11_gram89_left 0 0 2 4 (-88261083213693) true = box26365_11_gram90_right := by decide +kernel

private def box26365_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram90_left.bind (run row26365Orientation.signs 1 0x3240))).map Grid.toRows)
private def box26365_11_gram91_run0 : Option (Grid 12) := box26365_11_gram91_run0Rows.map Grid.ofRows
private theorem box26365_11_gram91_run0_eq : (box26365_11_gram90_left.bind (run row26365Orientation.signs 1 0x3240)) = box26365_11_gram91_run0 := by decide +kernel

private theorem box26365_11_gram91_run : box26365_11_gram90_left.bind (run row26365Orientation.signs 1 0x3240) = box26365_11_gram91_run0 :=
  box26365_11_gram91_run0_eq

private def box26365_11_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram91_run0 0 0 2 9 (-196800792545669) false).map Grid.toRows)
private def box26365_11_gram91_left : Option (Grid 12) := box26365_11_gram91_leftRows.map Grid.ofRows
private theorem box26365_11_gram91_left_eq : splitChild? row26365Orientation.signs box26365_11_gram91_run0 0 0 2 9 (-196800792545669) false = box26365_11_gram91_left := by decide +kernel

private def box26365_11_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram91_run0 0 0 2 9 (-196800792545669) true).map Grid.toRows)
private def box26365_11_gram91_right : Option (Grid 12) := box26365_11_gram91_rightRows.map Grid.ofRows
private theorem box26365_11_gram91_right_eq : splitChild? row26365Orientation.signs box26365_11_gram91_run0 0 0 2 9 (-196800792545669) true = box26365_11_gram91_right := by decide +kernel

private def box26365_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram91_left.bind (run row26365Orientation.signs 32 0xb281b271b18071402130b120b1a57195a165b0746593b4829182b08270827542b53281326381526154215321b4809840874063408240324084203210b287a1865293b4838143b382b082614280428261526180613241a821872153218460874021406120b2872174804390426042876184607140713073206074736490727042a2945293769274929642))).map Grid.toRows)
private def box26365_11_gram92_run0 : Option (Grid 12) := box26365_11_gram92_run0Rows.map Grid.ofRows
private theorem box26365_11_gram92_run0_eq : (box26365_11_gram91_left.bind (run row26365Orientation.signs 32 0xb281b271b18071402130b120b1a57195a165b0746593b4829182b08270827542b53281326381526154215321b4809840874063408240324084203210b287a1865293b4838143b382b082614280428261526180613241a821872153218460874021406120b2872174804390426042876184607140713073206074736490727042a2945293769274929642)) = box26365_11_gram92_run0 := by decide +kernel

private def box26365_11_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram92_run0.bind (run row26365Orientation.signs 32 0xb281b271b18071402130b120b1a57195a165b0746593b4829182b08270827542b53281326381526154215321b4809840874063408240324084203210b287a1865293b4838143b382b082))).map Grid.toRows)
private def box26365_11_gram92_run32 : Option (Grid 12) := box26365_11_gram92_run32Rows.map Grid.ofRows
private theorem box26365_11_gram92_run32_eq : (box26365_11_gram92_run0.bind (run row26365Orientation.signs 32 0xb281b271b18071402130b120b1a57195a165b0746593b4829182b08270827542b53281326381526154215321b4809840874063408240324084203210b287a1865293b4838143b382b082)) = box26365_11_gram92_run32 := by decide +kernel

private def box26365_11_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram92_run32.bind (run row26365Orientation.signs 5 0xb281b271b18071402130))).map Grid.toRows)
private def box26365_11_gram92_run64 : Option (Grid 12) := box26365_11_gram92_run64Rows.map Grid.ofRows
private theorem box26365_11_gram92_run64_eq : (box26365_11_gram92_run32.bind (run row26365Orientation.signs 5 0xb281b271b18071402130)) = box26365_11_gram92_run64 := by decide +kernel

private theorem box26365_11_gram92_run : box26365_11_gram91_left.bind (run row26365Orientation.signs 69 0xb281b271b18071402130b120b1a57195a165b0746593b4829182b08270827542b53281326381526154215321b4809840874063408240324084203210b287a1865293b4838143b382b082614280428261526180613241a821872153218460874021406120b2872174804390426042876184607140713073206074736490727042a2945293769274929642) = box26365_11_gram92_run64 :=
  run_from_eq row26365Orientation.signs 32 37 0xb281b271b18071402130b120b1a57195a165b0746593b4829182b08270827542b53281326381526154215321b4809840874063408240324084203210b287a1865293b4838143b382b082614280428261526180613241a821872153218460874021406120b2872174804390426042876184607140713073206074736490727042a2945293769274929642 box26365_11_gram92_run0_eq (run_from_eq row26365Orientation.signs 32 5 0xb281b271b18071402130b120b1a57195a165b0746593b4829182b08270827542b53281326381526154215321b4809840874063408240324084203210b287a1865293b4838143b382b082 box26365_11_gram92_run32_eq (box26365_11_gram92_run64_eq))

def box26365_11_gram92 : Tree 12 := .close 69 0xb281b271b18071402130b120b1a57195a165b0746593b4829182b08270827542b53281326381526154215321b4809840874063408240324084203210b287a1865293b4838143b382b082614280428261526180613241a821872153218460874021406120b2872174804390426042876184607140713073206074736490727042a2945293769274929642
private theorem box26365_11_gram92_checked : box26365_11_gram92.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram91_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram92_run (by decide +kernel)

private def box26365_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram91_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a1656593b972b54254215321b980b48098406340824084203210b287b1a6a1865293b4838143b382b082908280428261526180613241a82187218460984087402140b287a16561942174986465938043906290426042638187617621846063407140913071307320609490727642714270427364769274929642))).map Grid.toRows)
private def box26365_11_gram93_run0 : Option (Grid 12) := box26365_11_gram93_run0Rows.map Grid.ofRows
private theorem box26365_11_gram93_run0_eq : (box26365_11_gram91_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a1656593b972b54254215321b980b48098406340824084203210b287b1a6a1865293b4838143b382b082908280428261526180613241a82187218460984087402140b287a16561942174986465938043906290426042638187617621846063407140913071307320609490727642714270427364769274929642)) = box26365_11_gram93_run0 := by decide +kernel

private def box26365_11_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram93_run0.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a1656593b972b54254215321b980b48098406340824084203210b287b1a6a1865293b4838143b382b082908280428261526180613241a8218721))).map Grid.toRows)
private def box26365_11_gram93_run32 : Option (Grid 12) := box26365_11_gram93_run32Rows.map Grid.ofRows
private theorem box26365_11_gram93_run32_eq : (box26365_11_gram93_run0.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a1656593b972b54254215321b980b48098406340824084203210b287b1a6a1865293b4838143b382b082908280428261526180613241a8218721)) = box26365_11_gram93_run32 := by decide +kernel

private theorem box26365_11_gram93_run : box26365_11_gram91_right.bind (run row26365Orientation.signs 64 0x21b8b297b1a5a1656593b972b54254215321b980b48098406340824084203210b287b1a6a1865293b4838143b382b082908280428261526180613241a82187218460984087402140b287a16561942174986465938043906290426042638187617621846063407140913071307320609490727642714270427364769274929642) = box26365_11_gram93_run32 :=
  run_from_eq row26365Orientation.signs 32 32 0x21b8b297b1a5a1656593b972b54254215321b980b48098406340824084203210b287b1a6a1865293b4838143b382b082908280428261526180613241a82187218460984087402140b287a16561942174986465938043906290426042638187617621846063407140913071307320609490727642714270427364769274929642 box26365_11_gram93_run0_eq (box26365_11_gram93_run32_eq)

def box26365_11_gram93 : Tree 12 := .close 64 0x21b8b297b1a5a1656593b972b54254215321b980b48098406340824084203210b287b1a6a1865293b4838143b382b082908280428261526180613241a82187218460984087402140b287a16561942174986465938043906290426042638187617621846063407140913071307320609490727642714270427364769274929642
private theorem box26365_11_gram93_checked : box26365_11_gram93.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram91_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram93_run (by decide +kernel)

def box26365_11_gram91 : Tree 12 := .split 1 0x3240 2 9 (-196800792545669) box26365_11_gram92 box26365_11_gram93
private theorem box26365_11_gram91_checked : box26365_11_gram91.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram90_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram91_run box26365_11_gram91_left_eq box26365_11_gram91_right_eq box26365_11_gram92_checked box26365_11_gram93_checked

private def box26365_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram90_right.bind (run row26365Orientation.signs 10 0x8740843087208042704284308043749284628042))).map Grid.toRows)
private def box26365_11_gram94_run0 : Option (Grid 12) := box26365_11_gram94_run0Rows.map Grid.ofRows
private theorem box26365_11_gram94_run0_eq : (box26365_11_gram90_right.bind (run row26365Orientation.signs 10 0x8740843087208042704284308043749284628042)) = box26365_11_gram94_run0 := by decide +kernel

private theorem box26365_11_gram94_run : box26365_11_gram90_right.bind (run row26365Orientation.signs 10 0x8740843087208042704284308043749284628042) = box26365_11_gram94_run0 :=
  box26365_11_gram94_run0_eq

def box26365_11_gram94 : Tree 12 := .close 10 0x8740843087208042704284308043749284628042
private theorem box26365_11_gram94_checked : box26365_11_gram94.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram90_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram94_run (by decide +kernel)

def box26365_11_gram90 : Tree 12 := .split 0 0x0 2 4 (-88261083213693) box26365_11_gram91 box26365_11_gram94
private theorem box26365_11_gram90_checked : box26365_11_gram90.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram89_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram90_run box26365_11_gram90_left_eq box26365_11_gram90_right_eq box26365_11_gram91_checked box26365_11_gram94_checked

private def box26365_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram89_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_11_gram95_run0 : Option (Grid 12) := box26365_11_gram95_run0Rows.map Grid.ofRows
private theorem box26365_11_gram95_run0_eq : (box26365_11_gram89_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_11_gram95_run0 := by decide +kernel

private theorem box26365_11_gram95_run : box26365_11_gram89_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_11_gram95_run0 :=
  box26365_11_gram95_run0_eq

private def box26365_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram95_run0 0 0 2 4 (-88261083213693) false).map Grid.toRows)
private def box26365_11_gram95_left : Option (Grid 12) := box26365_11_gram95_leftRows.map Grid.ofRows
private theorem box26365_11_gram95_left_eq : splitChild? row26365Orientation.signs box26365_11_gram95_run0 0 0 2 4 (-88261083213693) false = box26365_11_gram95_left := by decide +kernel

private def box26365_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram95_run0 0 0 2 4 (-88261083213693) true).map Grid.toRows)
private def box26365_11_gram95_right : Option (Grid 12) := box26365_11_gram95_rightRows.map Grid.ofRows
private theorem box26365_11_gram95_right_eq : splitChild? row26365Orientation.signs box26365_11_gram95_run0 0 0 2 4 (-88261083213693) true = box26365_11_gram95_right := by decide +kernel

private def box26365_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram95_left.bind (run row26365Orientation.signs 1 0x3240))).map Grid.toRows)
private def box26365_11_gram96_run0 : Option (Grid 12) := box26365_11_gram96_run0Rows.map Grid.ofRows
private theorem box26365_11_gram96_run0_eq : (box26365_11_gram95_left.bind (run row26365Orientation.signs 1 0x3240)) = box26365_11_gram96_run0 := by decide +kernel

private theorem box26365_11_gram96_run : box26365_11_gram95_left.bind (run row26365Orientation.signs 1 0x3240) = box26365_11_gram96_run0 :=
  box26365_11_gram96_run0_eq

private def box26365_11_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram96_run0 0 0 2 9 (-173960149593593) false).map Grid.toRows)
private def box26365_11_gram96_left : Option (Grid 12) := box26365_11_gram96_leftRows.map Grid.ofRows
private theorem box26365_11_gram96_left_eq : splitChild? row26365Orientation.signs box26365_11_gram96_run0 0 0 2 9 (-173960149593593) false = box26365_11_gram96_left := by decide +kernel

private def box26365_11_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram96_run0 0 0 2 9 (-173960149593593) true).map Grid.toRows)
private def box26365_11_gram96_right : Option (Grid 12) := box26365_11_gram96_rightRows.map Grid.ofRows
private theorem box26365_11_gram96_right_eq : splitChild? row26365Orientation.signs box26365_11_gram96_run0 0 0 2 9 (-173960149593593) true = box26365_11_gram96_right := by decide +kernel

private def box26365_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram96_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b972b542813265a152a1a2615421b980b4809840824032408420b287a1865293b4838143b08280428261526180613241a8218721846087402140b287a1656194219465936042876180617621846063409140714091307130732060747364907271427042a297769274929642))).map Grid.toRows)
private def box26365_11_gram97_run0 : Option (Grid 12) := box26365_11_gram97_run0Rows.map Grid.ofRows
private theorem box26365_11_gram97_run0_eq : (box26365_11_gram96_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b972b542813265a152a1a2615421b980b4809840824032408420b287a1865293b4838143b08280428261526180613241a8218721846087402140b287a1656194219465936042876180617621846063409140714091307130732060747364907271427042a297769274929642)) = box26365_11_gram97_run0 := by decide +kernel

private def box26365_11_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram97_run0.bind (run row26365Orientation.signs 26 0x21b8b297b1a5a165b972b542813265a152a1a2615421b980b4809840824032408420b287a1865293b4838143b082804282615261))).map Grid.toRows)
private def box26365_11_gram97_run32 : Option (Grid 12) := box26365_11_gram97_run32Rows.map Grid.ofRows
private theorem box26365_11_gram97_run32_eq : (box26365_11_gram97_run0.bind (run row26365Orientation.signs 26 0x21b8b297b1a5a165b972b542813265a152a1a2615421b980b4809840824032408420b287a1865293b4838143b082804282615261)) = box26365_11_gram97_run32 := by decide +kernel

private theorem box26365_11_gram97_run : box26365_11_gram96_left.bind (run row26365Orientation.signs 58 0x21b8b297b1a5a165b972b542813265a152a1a2615421b980b4809840824032408420b287a1865293b4838143b08280428261526180613241a8218721846087402140b287a1656194219465936042876180617621846063409140714091307130732060747364907271427042a297769274929642) = box26365_11_gram97_run32 :=
  run_from_eq row26365Orientation.signs 32 26 0x21b8b297b1a5a165b972b542813265a152a1a2615421b980b4809840824032408420b287a1865293b4838143b08280428261526180613241a8218721846087402140b287a1656194219465936042876180617621846063409140714091307130732060747364907271427042a297769274929642 box26365_11_gram97_run0_eq (box26365_11_gram97_run32_eq)

def box26365_11_gram97 : Tree 12 := .close 58 0x21b8b297b1a5a165b972b542813265a152a1a2615421b980b4809840824032408420b287a1865293b4838143b08280428261526180613241a8218721846087402140b287a1656194219465936042876180617621846063409140714091307130732060747364907271427042a297769274929642
private theorem box26365_11_gram97_checked : box26365_11_gram97.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram96_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram97_run (by decide +kernel)

private def box26365_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram96_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b54265a152a1a2615421b980b48098408240b287a186a16598645293b4838143b382b0828042826180613241a82184608740934021408720b287619421948764659390426042806184609340634091409130a2979072607287427642704274929642))).map Grid.toRows)
private def box26365_11_gram98_run0 : Option (Grid 12) := box26365_11_gram98_run0Rows.map Grid.ofRows
private theorem box26365_11_gram98_run0_eq : (box26365_11_gram96_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b54265a152a1a2615421b980b48098408240b287a186a16598645293b4838143b382b0828042826180613241a82184608740934021408720b287619421948764659390426042806184609340634091409130a2979072607287427642704274929642)) = box26365_11_gram98_run0 := by decide +kernel

private def box26365_11_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram98_run0.bind (run row26365Orientation.signs 21 0x21b8b297b1a5a165b54265a152a1a2615421b980b48098408240b287a186a16598645293b4838143b382))).map Grid.toRows)
private def box26365_11_gram98_run32 : Option (Grid 12) := box26365_11_gram98_run32Rows.map Grid.ofRows
private theorem box26365_11_gram98_run32_eq : (box26365_11_gram98_run0.bind (run row26365Orientation.signs 21 0x21b8b297b1a5a165b54265a152a1a2615421b980b48098408240b287a186a16598645293b4838143b382)) = box26365_11_gram98_run32 := by decide +kernel

private theorem box26365_11_gram98_run : box26365_11_gram96_right.bind (run row26365Orientation.signs 53 0x21b8b297b1a5a165b54265a152a1a2615421b980b48098408240b287a186a16598645293b4838143b382b0828042826180613241a82184608740934021408720b287619421948764659390426042806184609340634091409130a2979072607287427642704274929642) = box26365_11_gram98_run32 :=
  run_from_eq row26365Orientation.signs 32 21 0x21b8b297b1a5a165b54265a152a1a2615421b980b48098408240b287a186a16598645293b4838143b382b0828042826180613241a82184608740934021408720b287619421948764659390426042806184609340634091409130a2979072607287427642704274929642 box26365_11_gram98_run0_eq (box26365_11_gram98_run32_eq)

def box26365_11_gram98 : Tree 12 := .close 53 0x21b8b297b1a5a165b54265a152a1a2615421b980b48098408240b287a186a16598645293b4838143b382b0828042826180613241a82184608740934021408720b287619421948764659390426042806184609340634091409130a2979072607287427642704274929642
private theorem box26365_11_gram98_checked : box26365_11_gram98.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram96_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram98_run (by decide +kernel)

def box26365_11_gram96 : Tree 12 := .split 1 0x3240 2 9 (-173960149593593) box26365_11_gram97 box26365_11_gram98
private theorem box26365_11_gram96_checked : box26365_11_gram96.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram95_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram96_run box26365_11_gram96_left_eq box26365_11_gram96_right_eq box26365_11_gram97_checked box26365_11_gram98_checked

private def box26365_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram95_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080437492846280427042))).map Grid.toRows)
private def box26365_11_gram99_run0 : Option (Grid 12) := box26365_11_gram99_run0Rows.map Grid.ofRows
private theorem box26365_11_gram99_run0_eq : (box26365_11_gram95_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080437492846280427042)) = box26365_11_gram99_run0 := by decide +kernel

private theorem box26365_11_gram99_run : box26365_11_gram95_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080437492846280427042) = box26365_11_gram99_run0 :=
  box26365_11_gram99_run0_eq

def box26365_11_gram99 : Tree 12 := .close 11 0x80728042847087408430872080437492846280427042
private theorem box26365_11_gram99_checked : box26365_11_gram99.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram95_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram99_run (by decide +kernel)

def box26365_11_gram95 : Tree 12 := .split 1 0x7492 2 4 (-88261083213693) box26365_11_gram96 box26365_11_gram99
private theorem box26365_11_gram95_checked : box26365_11_gram95.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram89_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram95_run box26365_11_gram95_left_eq box26365_11_gram95_right_eq box26365_11_gram96_checked box26365_11_gram99_checked

def box26365_11_gram89 : Tree 12 := .split 1 0x8462 2 9 (-185380471069631) box26365_11_gram90 box26365_11_gram95
private theorem box26365_11_gram89_checked : box26365_11_gram89.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram88_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram89_run box26365_11_gram89_left_eq box26365_11_gram89_right_eq box26365_11_gram90_checked box26365_11_gram95_checked

private def box26365_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram88_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042))).map Grid.toRows)
private def box26365_11_gram100_run0 : Option (Grid 12) := box26365_11_gram100_run0Rows.map Grid.ofRows
private theorem box26365_11_gram100_run0_eq : (box26365_11_gram88_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042)) = box26365_11_gram100_run0 := by decide +kernel

private theorem box26365_11_gram100_run : box26365_11_gram88_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042) = box26365_11_gram100_run0 :=
  box26365_11_gram100_run0_eq

def box26365_11_gram100 : Tree 12 := .close 6 0x824084308420804384628042
private theorem box26365_11_gram100_checked : box26365_11_gram100.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram88_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram100_run (by decide +kernel)

def box26365_11_gram88 : Tree 12 := .split 0 0x0 2 4 (-68715418450049) box26365_11_gram89 box26365_11_gram100
private theorem box26365_11_gram88_checked : box26365_11_gram88.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram87_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram88_run box26365_11_gram88_left_eq box26365_11_gram88_right_eq box26365_11_gram89_checked box26365_11_gram100_checked

private theorem box26365_11_gram101_run : box26365_11_gram87_right.bind (run row26365Orientation.signs 0 0x0) = box26365_11_gram87_right :=
  run_from_zero row26365Orientation.signs 0 box26365_11_gram87_right

private def box26365_11_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram87_right 0 0 2 4 (-68715418450049) false).map Grid.toRows)
private def box26365_11_gram101_left : Option (Grid 12) := box26365_11_gram101_leftRows.map Grid.ofRows
private theorem box26365_11_gram101_left_eq : splitChild? row26365Orientation.signs box26365_11_gram87_right 0 0 2 4 (-68715418450049) false = box26365_11_gram101_left := by decide +kernel

private def box26365_11_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram87_right 0 0 2 4 (-68715418450049) true).map Grid.toRows)
private def box26365_11_gram101_right : Option (Grid 12) := box26365_11_gram101_rightRows.map Grid.ofRows
private theorem box26365_11_gram101_right_eq : splitChild? row26365Orientation.signs box26365_11_gram87_right 0 0 2 4 (-68715418450049) true = box26365_11_gram101_right := by decide +kernel

private def box26365_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram101_left.bind (run row26365Orientation.signs 1 0x8462))).map Grid.toRows)
private def box26365_11_gram102_run0 : Option (Grid 12) := box26365_11_gram102_run0Rows.map Grid.ofRows
private theorem box26365_11_gram102_run0_eq : (box26365_11_gram101_left.bind (run row26365Orientation.signs 1 0x8462)) = box26365_11_gram102_run0 := by decide +kernel

private theorem box26365_11_gram102_run : box26365_11_gram101_left.bind (run row26365Orientation.signs 1 0x8462) = box26365_11_gram102_run0 :=
  box26365_11_gram102_run0_eq

private def box26365_11_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram102_run0 0 0 2 9 (-139699185165479) false).map Grid.toRows)
private def box26365_11_gram102_left : Option (Grid 12) := box26365_11_gram102_leftRows.map Grid.ofRows
private theorem box26365_11_gram102_left_eq : splitChild? row26365Orientation.signs box26365_11_gram102_run0 0 0 2 9 (-139699185165479) false = box26365_11_gram102_left := by decide +kernel

private def box26365_11_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram102_run0 0 0 2 9 (-139699185165479) true).map Grid.toRows)
private def box26365_11_gram102_right : Option (Grid 12) := box26365_11_gram102_rightRows.map Grid.ofRows
private theorem box26365_11_gram102_right_eq : splitChild? row26365Orientation.signs box26365_11_gram102_run0 0 0 2 9 (-139699185165479) true = box26365_11_gram102_right := by decide +kernel

private def box26365_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram102_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_11_gram103_run0 : Option (Grid 12) := box26365_11_gram103_run0Rows.map Grid.ofRows
private theorem box26365_11_gram103_run0_eq : (box26365_11_gram102_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_11_gram103_run0 := by decide +kernel

private theorem box26365_11_gram103_run : box26365_11_gram102_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_11_gram103_run0 :=
  box26365_11_gram103_run0_eq

private def box26365_11_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram103_run0 0 0 2 4 (-88261083213693) false).map Grid.toRows)
private def box26365_11_gram103_left : Option (Grid 12) := box26365_11_gram103_leftRows.map Grid.ofRows
private theorem box26365_11_gram103_left_eq : splitChild? row26365Orientation.signs box26365_11_gram103_run0 0 0 2 4 (-88261083213693) false = box26365_11_gram103_left := by decide +kernel

private def box26365_11_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram103_run0 0 0 2 4 (-88261083213693) true).map Grid.toRows)
private def box26365_11_gram103_right : Option (Grid 12) := box26365_11_gram103_rightRows.map Grid.ofRows
private theorem box26365_11_gram103_right_eq : splitChild? row26365Orientation.signs box26365_11_gram103_run0 0 0 2 4 (-88261083213693) true = box26365_11_gram103_right := by decide +kernel

private def box26365_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram103_left.bind (run row26365Orientation.signs 2 0xa2643240))).map Grid.toRows)
private def box26365_11_gram104_run0 : Option (Grid 12) := box26365_11_gram104_run0Rows.map Grid.ofRows
private theorem box26365_11_gram104_run0_eq : (box26365_11_gram103_left.bind (run row26365Orientation.signs 2 0xa2643240)) = box26365_11_gram104_run0 := by decide +kernel

private theorem box26365_11_gram104_run : box26365_11_gram103_left.bind (run row26365Orientation.signs 2 0xa2643240) = box26365_11_gram104_run0 :=
  box26365_11_gram104_run0_eq

private def box26365_11_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram104_run0 0 0 2 9 (-151119506641517) false).map Grid.toRows)
private def box26365_11_gram104_left : Option (Grid 12) := box26365_11_gram104_leftRows.map Grid.ofRows
private theorem box26365_11_gram104_left_eq : splitChild? row26365Orientation.signs box26365_11_gram104_run0 0 0 2 9 (-151119506641517) false = box26365_11_gram104_left := by decide +kernel

private def box26365_11_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram104_run0 0 0 2 9 (-151119506641517) true).map Grid.toRows)
private def box26365_11_gram104_right : Option (Grid 12) := box26365_11_gram104_rightRows.map Grid.ofRows
private theorem box26365_11_gram104_right_eq : splitChild? row26365Orientation.signs box26365_11_gram104_run0 0 0 2 9 (-151119506641517) true = box26365_11_gram104_right := by decide +kernel

private def box26365_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram104_left.bind (run row26365Orientation.signs 32 0xb297b2855293b58252a1a26185215321b980984082403240321085bab5a9b0a9b9a7b297a195a0945293b983b382b082a74280429832a861a26182618061a951a0513241a8218460934091402140a186a165619421949864659390426042846063409140913060949072a8427042a29774929642))).map Grid.toRows)
private def box26365_11_gram105_run0 : Option (Grid 12) := box26365_11_gram105_run0Rows.map Grid.ofRows
private theorem box26365_11_gram105_run0_eq : (box26365_11_gram104_left.bind (run row26365Orientation.signs 32 0xb297b2855293b58252a1a26185215321b980984082403240321085bab5a9b0a9b9a7b297a195a0945293b983b382b082a74280429832a861a26182618061a951a0513241a8218460934091402140a186a165619421949864659390426042846063409140913060949072a8427042a29774929642)) = box26365_11_gram105_run0 := by decide +kernel

private def box26365_11_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram105_run0.bind (run row26365Orientation.signs 26 0xb297b2855293b58252a1a26185215321b980984082403240321085bab5a9b0a9b9a7b297a195a0945293b983b382b082a7428042))).map Grid.toRows)
private def box26365_11_gram105_run32 : Option (Grid 12) := box26365_11_gram105_run32Rows.map Grid.ofRows
private theorem box26365_11_gram105_run32_eq : (box26365_11_gram105_run0.bind (run row26365Orientation.signs 26 0xb297b2855293b58252a1a26185215321b980984082403240321085bab5a9b0a9b9a7b297a195a0945293b983b382b082a7428042)) = box26365_11_gram105_run32 := by decide +kernel

private theorem box26365_11_gram105_run : box26365_11_gram104_left.bind (run row26365Orientation.signs 58 0xb297b2855293b58252a1a26185215321b980984082403240321085bab5a9b0a9b9a7b297a195a0945293b983b382b082a74280429832a861a26182618061a951a0513241a8218460934091402140a186a165619421949864659390426042846063409140913060949072a8427042a29774929642) = box26365_11_gram105_run32 :=
  run_from_eq row26365Orientation.signs 32 26 0xb297b2855293b58252a1a26185215321b980984082403240321085bab5a9b0a9b9a7b297a195a0945293b983b382b082a74280429832a861a26182618061a951a0513241a8218460934091402140a186a165619421949864659390426042846063409140913060949072a8427042a29774929642 box26365_11_gram105_run0_eq (box26365_11_gram105_run32_eq)

def box26365_11_gram105 : Tree 12 := .close 58 0xb297b2855293b58252a1a26185215321b980984082403240321085bab5a9b0a9b9a7b297a195a0945293b983b382b082a74280429832a861a26182618061a951a0513241a8218460934091402140a186a165619421949864659390426042846063409140913060949072a8427042a29774929642
private theorem box26365_11_gram105_checked : box26365_11_gram105.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram104_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram105_run (by decide +kernel)

private def box26365_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram104_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_11_gram106_run0 : Option (Grid 12) := box26365_11_gram106_run0Rows.map Grid.ofRows
private theorem box26365_11_gram106_run0_eq : (box26365_11_gram104_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_11_gram106_run0 := by decide +kernel

private theorem box26365_11_gram106_run : box26365_11_gram104_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_11_gram106_run0 :=
  box26365_11_gram106_run0_eq

private def box26365_11_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram106_run0 0 0 2 4 (-98033915595515) false).map Grid.toRows)
private def box26365_11_gram106_left : Option (Grid 12) := box26365_11_gram106_leftRows.map Grid.ofRows
private theorem box26365_11_gram106_left_eq : splitChild? row26365Orientation.signs box26365_11_gram106_run0 0 0 2 4 (-98033915595515) false = box26365_11_gram106_left := by decide +kernel

private def box26365_11_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram106_run0 0 0 2 4 (-98033915595515) true).map Grid.toRows)
private def box26365_11_gram106_right : Option (Grid 12) := box26365_11_gram106_rightRows.map Grid.ofRows
private theorem box26365_11_gram106_right_eq : splitChild? row26365Orientation.signs box26365_11_gram106_run0 0 0 2 4 (-98033915595515) true = box26365_11_gram106_right := by decide +kernel

private def box26365_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram106_left.bind (run row26365Orientation.signs 3 0x942090727042))).map Grid.toRows)
private def box26365_11_gram107_run0 : Option (Grid 12) := box26365_11_gram107_run0Rows.map Grid.ofRows
private theorem box26365_11_gram107_run0_eq : (box26365_11_gram106_left.bind (run row26365Orientation.signs 3 0x942090727042)) = box26365_11_gram107_run0 := by decide +kernel

private theorem box26365_11_gram107_run : box26365_11_gram106_left.bind (run row26365Orientation.signs 3 0x942090727042) = box26365_11_gram107_run0 :=
  box26365_11_gram107_run0_eq

def box26365_11_gram107 : Tree 12 := .close 3 0x942090727042
private theorem box26365_11_gram107_checked : box26365_11_gram107.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram106_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram107_run (by decide +kernel)

private def box26365_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram106_right.bind (run row26365Orientation.signs 1 0x9042))).map Grid.toRows)
private def box26365_11_gram108_run0 : Option (Grid 12) := box26365_11_gram108_run0Rows.map Grid.ofRows
private theorem box26365_11_gram108_run0_eq : (box26365_11_gram106_right.bind (run row26365Orientation.signs 1 0x9042)) = box26365_11_gram108_run0 := by decide +kernel

private theorem box26365_11_gram108_run : box26365_11_gram106_right.bind (run row26365Orientation.signs 1 0x9042) = box26365_11_gram108_run0 :=
  box26365_11_gram108_run0_eq

def box26365_11_gram108 : Tree 12 := .close 1 0x9042
private theorem box26365_11_gram108_checked : box26365_11_gram108.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram106_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram108_run (by decide +kernel)

def box26365_11_gram106 : Tree 12 := .split 3 0x907270427492 2 4 (-98033915595515) box26365_11_gram107 box26365_11_gram108
private theorem box26365_11_gram106_checked : box26365_11_gram106.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram104_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram106_run box26365_11_gram106_left_eq box26365_11_gram106_right_eq box26365_11_gram107_checked box26365_11_gram108_checked

def box26365_11_gram104 : Tree 12 := .split 2 0xa2643240 2 9 (-151119506641517) box26365_11_gram105 box26365_11_gram106
private theorem box26365_11_gram104_checked : box26365_11_gram104.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram103_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram104_run box26365_11_gram104_left_eq box26365_11_gram104_right_eq box26365_11_gram105_checked box26365_11_gram106_checked

private def box26365_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram103_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080437492846280427042))).map Grid.toRows)
private def box26365_11_gram109_run0 : Option (Grid 12) := box26365_11_gram109_run0Rows.map Grid.ofRows
private theorem box26365_11_gram109_run0_eq : (box26365_11_gram103_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080437492846280427042)) = box26365_11_gram109_run0 := by decide +kernel

private theorem box26365_11_gram109_run : box26365_11_gram103_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080437492846280427042) = box26365_11_gram109_run0 :=
  box26365_11_gram109_run0_eq

def box26365_11_gram109 : Tree 12 := .close 11 0x80728042847087408430872080437492846280427042
private theorem box26365_11_gram109_checked : box26365_11_gram109.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram103_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram109_run (by decide +kernel)

def box26365_11_gram103 : Tree 12 := .split 1 0x7492 2 4 (-88261083213693) box26365_11_gram104 box26365_11_gram109
private theorem box26365_11_gram103_checked : box26365_11_gram103.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram102_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram103_run box26365_11_gram103_left_eq box26365_11_gram103_right_eq box26365_11_gram104_checked box26365_11_gram109_checked

private def box26365_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram102_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_11_gram110_run0 : Option (Grid 12) := box26365_11_gram110_run0Rows.map Grid.ofRows
private theorem box26365_11_gram110_run0_eq : (box26365_11_gram102_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_11_gram110_run0 := by decide +kernel

private theorem box26365_11_gram110_run : box26365_11_gram102_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_11_gram110_run0 :=
  box26365_11_gram110_run0_eq

private def box26365_11_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram110_run0 0 0 2 4 (-88261083213693) false).map Grid.toRows)
private def box26365_11_gram110_left : Option (Grid 12) := box26365_11_gram110_leftRows.map Grid.ofRows
private theorem box26365_11_gram110_left_eq : splitChild? row26365Orientation.signs box26365_11_gram110_run0 0 0 2 4 (-88261083213693) false = box26365_11_gram110_left := by decide +kernel

private def box26365_11_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_11_gram110_run0 0 0 2 4 (-88261083213693) true).map Grid.toRows)
private def box26365_11_gram110_right : Option (Grid 12) := box26365_11_gram110_rightRows.map Grid.ofRows
private theorem box26365_11_gram110_right_eq : splitChild? row26365Orientation.signs box26365_11_gram110_run0 0 0 2 4 (-88261083213693) true = box26365_11_gram110_right := by decide +kernel

private def box26365_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram110_left.bind (run row26365Orientation.signs 10 0x9270924090727042709674926092964276429042))).map Grid.toRows)
private def box26365_11_gram111_run0 : Option (Grid 12) := box26365_11_gram111_run0Rows.map Grid.ofRows
private theorem box26365_11_gram111_run0_eq : (box26365_11_gram110_left.bind (run row26365Orientation.signs 10 0x9270924090727042709674926092964276429042)) = box26365_11_gram111_run0 := by decide +kernel

private theorem box26365_11_gram111_run : box26365_11_gram110_left.bind (run row26365Orientation.signs 10 0x9270924090727042709674926092964276429042) = box26365_11_gram111_run0 :=
  box26365_11_gram111_run0_eq

def box26365_11_gram111 : Tree 12 := .close 10 0x9270924090727042709674926092964276429042
private theorem box26365_11_gram111_checked : box26365_11_gram111.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram110_left = true :=
  Tree.checkToFrom_close_eq box26365_11_gram111_run (by decide +kernel)

private def box26365_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram110_right.bind (run row26365Orientation.signs 6 0x742070646092964276429042))).map Grid.toRows)
private def box26365_11_gram112_run0 : Option (Grid 12) := box26365_11_gram112_run0Rows.map Grid.ofRows
private theorem box26365_11_gram112_run0_eq : (box26365_11_gram110_right.bind (run row26365Orientation.signs 6 0x742070646092964276429042)) = box26365_11_gram112_run0 := by decide +kernel

private theorem box26365_11_gram112_run : box26365_11_gram110_right.bind (run row26365Orientation.signs 6 0x742070646092964276429042) = box26365_11_gram112_run0 :=
  box26365_11_gram112_run0_eq

def box26365_11_gram112 : Tree 12 := .close 6 0x742070646092964276429042
private theorem box26365_11_gram112_checked : box26365_11_gram112.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram110_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram112_run (by decide +kernel)

def box26365_11_gram110 : Tree 12 := .split 1 0x7492 2 4 (-88261083213693) box26365_11_gram111 box26365_11_gram112
private theorem box26365_11_gram110_checked : box26365_11_gram110.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram102_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram110_run box26365_11_gram110_left_eq box26365_11_gram110_right_eq box26365_11_gram111_checked box26365_11_gram112_checked

def box26365_11_gram102 : Tree 12 := .split 1 0x8462 2 9 (-139699185165479) box26365_11_gram103 box26365_11_gram110
private theorem box26365_11_gram102_checked : box26365_11_gram102.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram101_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram102_run box26365_11_gram102_left_eq box26365_11_gram102_right_eq box26365_11_gram103_checked box26365_11_gram110_checked

private def box26365_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_11_gram101_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042))).map Grid.toRows)
private def box26365_11_gram113_run0 : Option (Grid 12) := box26365_11_gram113_run0Rows.map Grid.ofRows
private theorem box26365_11_gram113_run0_eq : (box26365_11_gram101_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042)) = box26365_11_gram113_run0 := by decide +kernel

private theorem box26365_11_gram113_run : box26365_11_gram101_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042) = box26365_11_gram113_run0 :=
  box26365_11_gram113_run0_eq

def box26365_11_gram113 : Tree 12 := .close 6 0x824084308420804384628042
private theorem box26365_11_gram113_checked : box26365_11_gram113.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram101_right = true :=
  Tree.checkToFrom_close_eq box26365_11_gram113_run (by decide +kernel)

def box26365_11_gram101 : Tree 12 := .split 0 0x0 2 4 (-68715418450049) box26365_11_gram102 box26365_11_gram113
private theorem box26365_11_gram101_checked : box26365_11_gram101.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram87_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram101_run box26365_11_gram101_left_eq box26365_11_gram101_right_eq box26365_11_gram102_checked box26365_11_gram113_checked

def box26365_11_gram87 : Tree 12 := .split 1 0x8462 2 9 (-162539828117555) box26365_11_gram88 box26365_11_gram101
theorem box26365_11_gram87_checked : box26365_11_gram87.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram87_run box26365_11_gram87_left_eq box26365_11_gram87_right_eq box26365_11_gram88_checked box26365_11_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
