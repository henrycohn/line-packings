module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram564_right.bind (run row27686Orientation.signs 1 0xa931))).map Grid.toRows)
private def box27686_28_gram588_run0 : Option (Grid 12) := box27686_28_gram588_run0Rows.map Grid.ofRows
private theorem box27686_28_gram588_run0_eq : (box27686_28_gram564_right.bind (run row27686Orientation.signs 1 0xa931)) = box27686_28_gram588_run0 := by decide +kernel

private theorem box27686_28_gram588_run : box27686_28_gram564_right.bind (run row27686Orientation.signs 1 0xa931) = box27686_28_gram588_run0 :=
  box27686_28_gram588_run0_eq

private def box27686_28_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram588_run0 0 0 1 7 (-100436670462334) false).map Grid.toRows)
private def box27686_28_gram588_left : Option (Grid 12) := box27686_28_gram588_leftRows.map Grid.ofRows
private theorem box27686_28_gram588_left_eq : splitChild? row27686Orientation.signs box27686_28_gram588_run0 0 0 1 7 (-100436670462334) false = box27686_28_gram588_left := by decide +kernel

private def box27686_28_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram588_run0 0 0 1 7 (-100436670462334) true).map Grid.toRows)
private def box27686_28_gram588_right : Option (Grid 12) := box27686_28_gram588_rightRows.map Grid.ofRows
private theorem box27686_28_gram588_right_eq : splitChild? row27686Orientation.signs box27686_28_gram588_run0 0 0 1 7 (-100436670462334) true = box27686_28_gram588_right := by decide +kernel

private def box27686_28_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram588_left.bind (run row27686Orientation.signs 12 0x849384719741983184317031403187a39143a37143717341))).map Grid.toRows)
private def box27686_28_gram589_run0 : Option (Grid 12) := box27686_28_gram589_run0Rows.map Grid.ofRows
private theorem box27686_28_gram589_run0_eq : (box27686_28_gram588_left.bind (run row27686Orientation.signs 12 0x849384719741983184317031403187a39143a37143717341)) = box27686_28_gram589_run0 := by decide +kernel

private theorem box27686_28_gram589_run : box27686_28_gram588_left.bind (run row27686Orientation.signs 12 0x849384719741983184317031403187a39143a37143717341) = box27686_28_gram589_run0 :=
  box27686_28_gram589_run0_eq

private def box27686_28_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram589_run0 0 0 1 10 (148886190359833) false).map Grid.toRows)
private def box27686_28_gram589_left : Option (Grid 12) := box27686_28_gram589_leftRows.map Grid.ofRows
private theorem box27686_28_gram589_left_eq : splitChild? row27686Orientation.signs box27686_28_gram589_run0 0 0 1 10 (148886190359833) false = box27686_28_gram589_left := by decide +kernel

private def box27686_28_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram589_run0 0 0 1 10 (148886190359833) true).map Grid.toRows)
private def box27686_28_gram589_right : Option (Grid 12) := box27686_28_gram589_rightRows.map Grid.ofRows
private theorem box27686_28_gram589_right_eq : splitChild? row27686Orientation.signs box27686_28_gram589_run0 0 0 1 10 (148886190359833) true = box27686_28_gram589_right := by decide +kernel

private def box27686_28_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram589_left.bind (run row27686Orientation.signs 5 0x984080a3a04175a1a471))).map Grid.toRows)
private def box27686_28_gram590_run0 : Option (Grid 12) := box27686_28_gram590_run0Rows.map Grid.ofRows
private theorem box27686_28_gram590_run0_eq : (box27686_28_gram589_left.bind (run row27686Orientation.signs 5 0x984080a3a04175a1a471)) = box27686_28_gram590_run0 := by decide +kernel

private theorem box27686_28_gram590_run : box27686_28_gram589_left.bind (run row27686Orientation.signs 5 0x984080a3a04175a1a471) = box27686_28_gram590_run0 :=
  box27686_28_gram590_run0_eq

private def box27686_28_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram590_run0 0 0 1 7 (-109699101743105) false).map Grid.toRows)
private def box27686_28_gram590_left : Option (Grid 12) := box27686_28_gram590_leftRows.map Grid.ofRows
private theorem box27686_28_gram590_left_eq : splitChild? row27686Orientation.signs box27686_28_gram590_run0 0 0 1 7 (-109699101743105) false = box27686_28_gram590_left := by decide +kernel

private def box27686_28_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram590_run0 0 0 1 7 (-109699101743105) true).map Grid.toRows)
private def box27686_28_gram590_right : Option (Grid 12) := box27686_28_gram590_rightRows.map Grid.ofRows
private theorem box27686_28_gram590_right_eq : splitChild? row27686Orientation.signs box27686_28_gram590_run0 0 0 1 7 (-109699101743105) true = box27686_28_gram590_right := by decide +kernel

private def box27686_28_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram590_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8b398b1988793b193ba8398735273917381735371a05132709740b39887939873a041504197317031503140319740914087a375a154a1a471a3715371437173417031))).map Grid.toRows)
private def box27686_28_gram591_run0 : Option (Grid 12) := box27686_28_gram591_run0Rows.map Grid.ofRows
private theorem box27686_28_gram591_run0_eq : (box27686_28_gram590_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8b398b1988793b193ba8398735273917381735371a05132709740b39887939873a041504197317031503140319740914087a375a154a1a471a3715371437173417031)) = box27686_28_gram591_run0 := by decide +kernel

private def box27686_28_gram591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram591_run0.bind (run row27686Orientation.signs 16 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8b398))).map Grid.toRows)
private def box27686_28_gram591_run32 : Option (Grid 12) := box27686_28_gram591_run32Rows.map Grid.ofRows
private theorem box27686_28_gram591_run32_eq : (box27686_28_gram591_run0.bind (run row27686Orientation.signs 16 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8b398)) = box27686_28_gram591_run32 := by decide +kernel

private theorem box27686_28_gram591_run : box27686_28_gram590_left.bind (run row27686Orientation.signs 48 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8b398b1988793b193ba8398735273917381735371a05132709740b39887939873a041504197317031503140319740914087a375a154a1a471a3715371437173417031) = box27686_28_gram591_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8b398b1988793b193ba8398735273917381735371a05132709740b39887939873a041504197317031503140319740914087a375a154a1a471a3715371437173417031 box27686_28_gram591_run0_eq (box27686_28_gram591_run32_eq)

def box27686_28_gram591 : Tree 12 := .close 48 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8b398b1988793b193ba8398735273917381735371a05132709740b39887939873a041504197317031503140319740914087a375a154a1a471a3715371437173417031
private theorem box27686_28_gram591_checked : box27686_28_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram590_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram591_run (by decide +kernel)

private def box27686_28_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram590_right.bind (run row27686Orientation.signs 32 0x70437341403143b9b375b793b573b371b790b1a5b06590a3b573b79292a0ba90a940a9b8b7a8b0a8b265b0659083b57360528091ba81b781b398b198b7948793b1939873a273927352739173817350419731327097409140b39880a387939873a07390435471a041703150314031974087a375a1a471a3715371437173417031))).map Grid.toRows)
private def box27686_28_gram592_run0 : Option (Grid 12) := box27686_28_gram592_run0Rows.map Grid.ofRows
private theorem box27686_28_gram592_run0_eq : (box27686_28_gram590_right.bind (run row27686Orientation.signs 32 0x70437341403143b9b375b793b573b371b790b1a5b06590a3b573b79292a0ba90a940a9b8b7a8b0a8b265b0659083b57360528091ba81b781b398b198b7948793b1939873a273927352739173817350419731327097409140b39880a387939873a07390435471a041703150314031974087a375a1a471a3715371437173417031)) = box27686_28_gram592_run0 := by decide +kernel

private def box27686_28_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram592_run0.bind (run row27686Orientation.signs 32 0x70437341403143b9b375b793b573b371b790b1a5b06590a3b573b79292a0ba90a940a9b8b7a8b0a8b265b0659083b57360528091ba81b781b398b198b7948793))).map Grid.toRows)
private def box27686_28_gram592_run32 : Option (Grid 12) := box27686_28_gram592_run32Rows.map Grid.ofRows
private theorem box27686_28_gram592_run32_eq : (box27686_28_gram592_run0.bind (run row27686Orientation.signs 32 0x70437341403143b9b375b793b573b371b790b1a5b06590a3b573b79292a0ba90a940a9b8b7a8b0a8b265b0659083b57360528091ba81b781b398b198b7948793)) = box27686_28_gram592_run32 := by decide +kernel

private theorem box27686_28_gram592_run : box27686_28_gram590_right.bind (run row27686Orientation.signs 64 0x70437341403143b9b375b793b573b371b790b1a5b06590a3b573b79292a0ba90a940a9b8b7a8b0a8b265b0659083b57360528091ba81b781b398b198b7948793b1939873a273927352739173817350419731327097409140b39880a387939873a07390435471a041703150314031974087a375a1a471a3715371437173417031) = box27686_28_gram592_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x70437341403143b9b375b793b573b371b790b1a5b06590a3b573b79292a0ba90a940a9b8b7a8b0a8b265b0659083b57360528091ba81b781b398b198b7948793b1939873a273927352739173817350419731327097409140b39880a387939873a07390435471a041703150314031974087a375a1a471a3715371437173417031 box27686_28_gram592_run0_eq (box27686_28_gram592_run32_eq)

def box27686_28_gram592 : Tree 12 := .close 64 0x70437341403143b9b375b793b573b371b790b1a5b06590a3b573b79292a0ba90a940a9b8b7a8b0a8b265b0659083b57360528091ba81b781b398b198b7948793b1939873a273927352739173817350419731327097409140b39880a387939873a07390435471a041703150314031974087a375a1a471a3715371437173417031
private theorem box27686_28_gram592_checked : box27686_28_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram590_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram592_run (by decide +kernel)

def box27686_28_gram590 : Tree 12 := .split 5 0x984080a3a04175a1a471 1 7 (-109699101743105) box27686_28_gram591 box27686_28_gram592
private theorem box27686_28_gram590_checked : box27686_28_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram589_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram590_run box27686_28_gram590_left_eq box27686_28_gram590_right_eq box27686_28_gram591_checked box27686_28_gram592_checked

private def box27686_28_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram589_right.bind (run row27686Orientation.signs 8 0x98409740914087a380a375a1a371a031))).map Grid.toRows)
private def box27686_28_gram593_run0 : Option (Grid 12) := box27686_28_gram593_run0Rows.map Grid.ofRows
private theorem box27686_28_gram593_run0_eq : (box27686_28_gram589_right.bind (run row27686Orientation.signs 8 0x98409740914087a380a375a1a371a031)) = box27686_28_gram593_run0 := by decide +kernel

private theorem box27686_28_gram593_run : box27686_28_gram589_right.bind (run row27686Orientation.signs 8 0x98409740914087a380a375a1a371a031) = box27686_28_gram593_run0 :=
  box27686_28_gram593_run0_eq

private def box27686_28_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram593_run0 0 0 1 7 (-109699101743105) false).map Grid.toRows)
private def box27686_28_gram593_left : Option (Grid 12) := box27686_28_gram593_leftRows.map Grid.ofRows
private theorem box27686_28_gram593_left_eq : splitChild? row27686Orientation.signs box27686_28_gram593_run0 0 0 1 7 (-109699101743105) false = box27686_28_gram593_left := by decide +kernel

private def box27686_28_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram593_run0 0 0 1 7 (-109699101743105) true).map Grid.toRows)
private def box27686_28_gram593_right : Option (Grid 12) := box27686_28_gram593_rightRows.map Grid.ofRows
private theorem box27686_28_gram593_right_eq : splitChild? row27686Orientation.signs box27686_28_gram593_run0 0 0 1 7 (-109699101743105) true = box27686_28_gram593_right := by decide +kernel

private def box27686_28_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram593_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a8b265b5735273ba81b78153713270a940b398b198b79490a38793b1939873a04170314031a9409740b3a8b39887a39873a073914375a1a471a3714371734197317031))).map Grid.toRows)
private def box27686_28_gram594_run0 : Option (Grid 12) := box27686_28_gram594_run0Rows.map Grid.ofRows
private theorem box27686_28_gram594_run0_eq : (box27686_28_gram593_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a8b265b5735273ba81b78153713270a940b398b198b79490a38793b1939873a04170314031a9409740b3a8b39887a39873a073914375a1a471a3714371734197317031)) = box27686_28_gram594_run0 := by decide +kernel

private def box27686_28_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram594_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753b732b3a9a9b8b7a8b265))).map Grid.toRows)
private def box27686_28_gram594_run32 : Option (Grid 12) := box27686_28_gram594_run32Rows.map Grid.ofRows
private theorem box27686_28_gram594_run32_eq : (box27686_28_gram594_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753b732b3a9a9b8b7a8b265)) = box27686_28_gram594_run32 := by decide +kernel

private theorem box27686_28_gram594_run : box27686_28_gram593_left.bind (run row27686Orientation.signs 41 0xb265b573b273b753b732b3a9a9b8b7a8b265b5735273ba81b78153713270a940b398b198b79490a38793b1939873a04170314031a9409740b3a8b39887a39873a073914375a1a471a3714371734197317031) = box27686_28_gram594_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb265b573b273b753b732b3a9a9b8b7a8b265b5735273ba81b78153713270a940b398b198b79490a38793b1939873a04170314031a9409740b3a8b39887a39873a073914375a1a471a3714371734197317031 box27686_28_gram594_run0_eq (box27686_28_gram594_run32_eq)

def box27686_28_gram594 : Tree 12 := .close 41 0xb265b573b273b753b732b3a9a9b8b7a8b265b5735273ba81b78153713270a940b398b198b79490a38793b1939873a04170314031a9409740b3a8b39887a39873a073914375a1a471a3714371734197317031
private theorem box27686_28_gram594_checked : box27686_28_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram593_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram594_run (by decide +kernel)

private def box27686_28_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram593_right.bind (run row27686Orientation.signs 32 0x529696b5b58496738573875384537692b5626352973196a092a032a0b4909140a620632085b9a9b895b8b2a8b098b265b06590a3b4938493b083a9739873b57395738573a2738273527360a2605282a1ba81b781857153718041504132a0a9409740b7a8b398b19875a390a380a38493b193ba839873a273527391732173a07387a154715371a03170315031403192703270a9409740b3a8b39887a381a3a983987375a1a471a37163715371437173417031))).map Grid.toRows)
private def box27686_28_gram595_run0 : Option (Grid 12) := box27686_28_gram595_run0Rows.map Grid.ofRows
private theorem box27686_28_gram595_run0_eq : (box27686_28_gram593_right.bind (run row27686Orientation.signs 32 0x529696b5b58496738573875384537692b5626352973196a092a032a0b4909140a620632085b9a9b895b8b2a8b098b265b06590a3b4938493b083a9739873b57395738573a2738273527360a2605282a1ba81b781857153718041504132a0a9409740b7a8b398b19875a390a380a38493b193ba839873a273527391732173a07387a154715371a03170315031403192703270a9409740b3a8b39887a381a3a983987375a1a471a37163715371437173417031)) = box27686_28_gram595_run0 := by decide +kernel

private def box27686_28_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram595_run0.bind (run row27686Orientation.signs 32 0x529696b5b58496738573875384537692b5626352973196a092a032a0b4909140a620632085b9a9b895b8b2a8b098b265b06590a3b4938493b083a9739873b57395738573a2738273527360a2605282a1ba81b781857153718041504132a0a9409740b7a8b398b19875a390a380a38493b193))).map Grid.toRows)
private def box27686_28_gram595_run32 : Option (Grid 12) := box27686_28_gram595_run32Rows.map Grid.ofRows
private theorem box27686_28_gram595_run32_eq : (box27686_28_gram595_run0.bind (run row27686Orientation.signs 32 0x529696b5b58496738573875384537692b5626352973196a092a032a0b4909140a620632085b9a9b895b8b2a8b098b265b06590a3b4938493b083a9739873b57395738573a2738273527360a2605282a1ba81b781857153718041504132a0a9409740b7a8b398b19875a390a380a38493b193)) = box27686_28_gram595_run32 := by decide +kernel

private def box27686_28_gram595_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram595_run32.bind (run row27686Orientation.signs 25 0x529696b5b58496738573875384537692b5626352973196a092a032a0b4909140a620632085b9a9b895b8b2a8b098b265b065))).map Grid.toRows)
private def box27686_28_gram595_run64 : Option (Grid 12) := box27686_28_gram595_run64Rows.map Grid.ofRows
private theorem box27686_28_gram595_run64_eq : (box27686_28_gram595_run32.bind (run row27686Orientation.signs 25 0x529696b5b58496738573875384537692b5626352973196a092a032a0b4909140a620632085b9a9b895b8b2a8b098b265b065)) = box27686_28_gram595_run64 := by decide +kernel

private theorem box27686_28_gram595_run : box27686_28_gram593_right.bind (run row27686Orientation.signs 89 0x529696b5b58496738573875384537692b5626352973196a092a032a0b4909140a620632085b9a9b895b8b2a8b098b265b06590a3b4938493b083a9739873b57395738573a2738273527360a2605282a1ba81b781857153718041504132a0a9409740b7a8b398b19875a390a380a38493b193ba839873a273527391732173a07387a154715371a03170315031403192703270a9409740b3a8b39887a381a3a983987375a1a471a37163715371437173417031) = box27686_28_gram595_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x529696b5b58496738573875384537692b5626352973196a092a032a0b4909140a620632085b9a9b895b8b2a8b098b265b06590a3b4938493b083a9739873b57395738573a2738273527360a2605282a1ba81b781857153718041504132a0a9409740b7a8b398b19875a390a380a38493b193ba839873a273527391732173a07387a154715371a03170315031403192703270a9409740b3a8b39887a381a3a983987375a1a471a37163715371437173417031 box27686_28_gram595_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x529696b5b58496738573875384537692b5626352973196a092a032a0b4909140a620632085b9a9b895b8b2a8b098b265b06590a3b4938493b083a9739873b57395738573a2738273527360a2605282a1ba81b781857153718041504132a0a9409740b7a8b398b19875a390a380a38493b193 box27686_28_gram595_run32_eq (box27686_28_gram595_run64_eq))

def box27686_28_gram595 : Tree 12 := .close 89 0x529696b5b58496738573875384537692b5626352973196a092a032a0b4909140a620632085b9a9b895b8b2a8b098b265b06590a3b4938493b083a9739873b57395738573a2738273527360a2605282a1ba81b781857153718041504132a0a9409740b7a8b398b19875a390a380a38493b193ba839873a273527391732173a07387a154715371a03170315031403192703270a9409740b3a8b39887a381a3a983987375a1a471a37163715371437173417031
private theorem box27686_28_gram595_checked : box27686_28_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram593_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram595_run (by decide +kernel)

def box27686_28_gram593 : Tree 12 := .split 8 0x98409740914087a380a375a1a371a031 1 7 (-109699101743105) box27686_28_gram594 box27686_28_gram595
private theorem box27686_28_gram593_checked : box27686_28_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram589_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram593_run box27686_28_gram593_left_eq box27686_28_gram593_right_eq box27686_28_gram594_checked box27686_28_gram595_checked

def box27686_28_gram589 : Tree 12 := .split 12 0x849384719741983184317031403187a39143a37143717341 1 10 (148886190359833) box27686_28_gram590 box27686_28_gram593
private theorem box27686_28_gram589_checked : box27686_28_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram588_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram589_run box27686_28_gram589_left_eq box27686_28_gram589_right_eq box27686_28_gram590_checked box27686_28_gram593_checked

private def box27686_28_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram588_right.bind (run row27686Orientation.signs 18 0x5031849392838273847153719831843170314031327087a3914375a1a371437173417031))).map Grid.toRows)
private def box27686_28_gram596_run0 : Option (Grid 12) := box27686_28_gram596_run0Rows.map Grid.ofRows
private theorem box27686_28_gram596_run0_eq : (box27686_28_gram588_right.bind (run row27686Orientation.signs 18 0x5031849392838273847153719831843170314031327087a3914375a1a371437173417031)) = box27686_28_gram596_run0 := by decide +kernel

private theorem box27686_28_gram596_run : box27686_28_gram588_right.bind (run row27686Orientation.signs 18 0x5031849392838273847153719831843170314031327087a3914375a1a371437173417031) = box27686_28_gram596_run0 :=
  box27686_28_gram596_run0_eq

private def box27686_28_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram596_run0 0 0 1 10 (148886190359833) false).map Grid.toRows)
private def box27686_28_gram596_left : Option (Grid 12) := box27686_28_gram596_leftRows.map Grid.ofRows
private theorem box27686_28_gram596_left_eq : splitChild? row27686Orientation.signs box27686_28_gram596_run0 0 0 1 10 (148886190359833) false = box27686_28_gram596_left := by decide +kernel

private def box27686_28_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram596_run0 0 0 1 10 (148886190359833) true).map Grid.toRows)
private def box27686_28_gram596_right : Option (Grid 12) := box27686_28_gram596_rightRows.map Grid.ofRows
private theorem box27686_28_gram596_right_eq : splitChild? row27686Orientation.signs box27686_28_gram596_run0 0 0 1 10 (148886190359833) true = box27686_28_gram596_right := by decide +kernel

private def box27686_28_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram596_left.bind (run row27686Orientation.signs 6 0x984080a387a175a1a471a031))).map Grid.toRows)
private def box27686_28_gram597_run0 : Option (Grid 12) := box27686_28_gram597_run0Rows.map Grid.ofRows
private theorem box27686_28_gram597_run0_eq : (box27686_28_gram596_left.bind (run row27686Orientation.signs 6 0x984080a387a175a1a471a031)) = box27686_28_gram597_run0 := by decide +kernel

private theorem box27686_28_gram597_run : box27686_28_gram596_left.bind (run row27686Orientation.signs 6 0x984080a387a175a1a471a031) = box27686_28_gram597_run0 :=
  box27686_28_gram597_run0_eq

private def box27686_28_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram597_run0 0 0 3 7 (-35888887411480) false).map Grid.toRows)
private def box27686_28_gram597_left : Option (Grid 12) := box27686_28_gram597_leftRows.map Grid.ofRows
private theorem box27686_28_gram597_left_eq : splitChild? row27686Orientation.signs box27686_28_gram597_run0 0 0 3 7 (-35888887411480) false = box27686_28_gram597_left := by decide +kernel

private def box27686_28_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram597_run0 0 0 3 7 (-35888887411480) true).map Grid.toRows)
private def box27686_28_gram597_right : Option (Grid 12) := box27686_28_gram597_rightRows.map Grid.ofRows
private theorem box27686_28_gram597_right_eq : splitChild? row27686Orientation.signs box27686_28_gram597_run0 0 0 3 7 (-35888887411480) true = box27686_28_gram597_right := by decide +kernel

private def box27686_28_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram597_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_28_gram598_run0 : Option (Grid 12) := box27686_28_gram598_run0Rows.map Grid.ofRows
private theorem box27686_28_gram598_run0_eq : (box27686_28_gram597_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_28_gram598_run0 := by decide +kernel

private theorem box27686_28_gram598_run : box27686_28_gram597_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_28_gram598_run0 :=
  box27686_28_gram598_run0_eq

def box27686_28_gram598 : Tree 12 := .close 1 0x3174
private theorem box27686_28_gram598_checked : box27686_28_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram597_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram598_run (by decide +kernel)

private def box27686_28_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram597_right.bind (run row27686Orientation.signs 25 0x6352914090a3a273527332a0a940a27332a090a3a27332a0a9406320a2736052a03132a0b783a2735273a073a37170313270))).map Grid.toRows)
private def box27686_28_gram599_run0 : Option (Grid 12) := box27686_28_gram599_run0Rows.map Grid.ofRows
private theorem box27686_28_gram599_run0_eq : (box27686_28_gram597_right.bind (run row27686Orientation.signs 25 0x6352914090a3a273527332a0a940a27332a090a3a27332a0a9406320a2736052a03132a0b783a2735273a073a37170313270)) = box27686_28_gram599_run0 := by decide +kernel

private theorem box27686_28_gram599_run : box27686_28_gram597_right.bind (run row27686Orientation.signs 25 0x6352914090a3a273527332a0a940a27332a090a3a27332a0a9406320a2736052a03132a0b783a2735273a073a37170313270) = box27686_28_gram599_run0 :=
  box27686_28_gram599_run0_eq

private def box27686_28_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram599_run0 0 0 1 7 (-91174239181563) false).map Grid.toRows)
private def box27686_28_gram599_left : Option (Grid 12) := box27686_28_gram599_leftRows.map Grid.ofRows
private theorem box27686_28_gram599_left_eq : splitChild? row27686Orientation.signs box27686_28_gram599_run0 0 0 1 7 (-91174239181563) false = box27686_28_gram599_left := by decide +kernel

private def box27686_28_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram599_run0 0 0 1 7 (-91174239181563) true).map Grid.toRows)
private def box27686_28_gram599_right : Option (Grid 12) := box27686_28_gram599_rightRows.map Grid.ofRows
private theorem box27686_28_gram599_right_eq : splitChild? row27686Orientation.signs box27686_28_gram599_run0 0 0 1 7 (-91174239181563) true = box27686_28_gram599_right := by decide +kernel

private def box27686_28_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram599_left.bind (run row27686Orientation.signs 32 0x219696a561a5a695a9659265a6932173a953a65395629652635295b6529696a392a3b5739573a2735273a653635295716371973132a0a94091409610b39861a5a675b79490a39873a27352739173a65363526052a041503140313270a9409740a073763275a1a471a3715371437197317031))).map Grid.toRows)
private def box27686_28_gram600_run0 : Option (Grid 12) := box27686_28_gram600_run0Rows.map Grid.ofRows
private theorem box27686_28_gram600_run0_eq : (box27686_28_gram599_left.bind (run row27686Orientation.signs 32 0x219696a561a5a695a9659265a6932173a953a65395629652635295b6529696a392a3b5739573a2735273a653635295716371973132a0a94091409610b39861a5a675b79490a39873a27352739173a65363526052a041503140313270a9409740a073763275a1a471a3715371437197317031)) = box27686_28_gram600_run0 := by decide +kernel

private def box27686_28_gram600_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram600_run0.bind (run row27686Orientation.signs 25 0x219696a561a5a695a9659265a6932173a953a65395629652635295b6529696a392a3b5739573a2735273a653635295716371))).map Grid.toRows)
private def box27686_28_gram600_run32 : Option (Grid 12) := box27686_28_gram600_run32Rows.map Grid.ofRows
private theorem box27686_28_gram600_run32_eq : (box27686_28_gram600_run0.bind (run row27686Orientation.signs 25 0x219696a561a5a695a9659265a6932173a953a65395629652635295b6529696a392a3b5739573a2735273a653635295716371)) = box27686_28_gram600_run32 := by decide +kernel

private theorem box27686_28_gram600_run : box27686_28_gram599_left.bind (run row27686Orientation.signs 57 0x219696a561a5a695a9659265a6932173a953a65395629652635295b6529696a392a3b5739573a2735273a653635295716371973132a0a94091409610b39861a5a675b79490a39873a27352739173a65363526052a041503140313270a9409740a073763275a1a471a3715371437197317031) = box27686_28_gram600_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x219696a561a5a695a9659265a6932173a953a65395629652635295b6529696a392a3b5739573a2735273a653635295716371973132a0a94091409610b39861a5a675b79490a39873a27352739173a65363526052a041503140313270a9409740a073763275a1a471a3715371437197317031 box27686_28_gram600_run0_eq (box27686_28_gram600_run32_eq)

def box27686_28_gram600 : Tree 12 := .close 57 0x219696a561a5a695a9659265a6932173a953a65395629652635295b6529696a392a3b5739573a2735273a653635295716371973132a0a94091409610b39861a5a675b79490a39873a27352739173a65363526052a041503140313270a9409740a073763275a1a471a3715371437197317031
private theorem box27686_28_gram600_checked : box27686_28_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram599_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram600_run (by decide +kernel)

private def box27686_28_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram599_right.bind (run row27686Orientation.signs 32 0x9354549395739562965295719731974091405296957496a392a390a39573a2735273a653635296a1547163719731a031403132a0a9409740914061a5a67590a3a973a2735273a073a65391436352763275a1a471a3715371437197419731703132a0))).map Grid.toRows)
private def box27686_28_gram601_run0 : Option (Grid 12) := box27686_28_gram601_run0Rows.map Grid.ofRows
private theorem box27686_28_gram601_run0_eq : (box27686_28_gram599_right.bind (run row27686Orientation.signs 32 0x9354549395739562965295719731974091405296957496a392a390a39573a2735273a653635296a1547163719731a031403132a0a9409740914061a5a67590a3a973a2735273a073a65391436352763275a1a471a3715371437197419731703132a0)) = box27686_28_gram601_run0 := by decide +kernel

private def box27686_28_gram601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram601_run0.bind (run row27686Orientation.signs 17 0x9354549395739562965295719731974091405296957496a392a390a39573a2735273))).map Grid.toRows)
private def box27686_28_gram601_run32 : Option (Grid 12) := box27686_28_gram601_run32Rows.map Grid.ofRows
private theorem box27686_28_gram601_run32_eq : (box27686_28_gram601_run0.bind (run row27686Orientation.signs 17 0x9354549395739562965295719731974091405296957496a392a390a39573a2735273)) = box27686_28_gram601_run32 := by decide +kernel

private theorem box27686_28_gram601_run : box27686_28_gram599_right.bind (run row27686Orientation.signs 49 0x9354549395739562965295719731974091405296957496a392a390a39573a2735273a653635296a1547163719731a031403132a0a9409740914061a5a67590a3a973a2735273a073a65391436352763275a1a471a3715371437197419731703132a0) = box27686_28_gram601_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x9354549395739562965295719731974091405296957496a392a390a39573a2735273a653635296a1547163719731a031403132a0a9409740914061a5a67590a3a973a2735273a073a65391436352763275a1a471a3715371437197419731703132a0 box27686_28_gram601_run0_eq (box27686_28_gram601_run32_eq)

def box27686_28_gram601 : Tree 12 := .close 49 0x9354549395739562965295719731974091405296957496a392a390a39573a2735273a653635296a1547163719731a031403132a0a9409740914061a5a67590a3a973a2735273a073a65391436352763275a1a471a3715371437197419731703132a0
private theorem box27686_28_gram601_checked : box27686_28_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram599_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram601_run (by decide +kernel)

def box27686_28_gram599 : Tree 12 := .split 25 0x6352914090a3a273527332a0a940a27332a090a3a27332a0a9406320a2736052a03132a0b783a2735273a073a37170313270 1 7 (-91174239181563) box27686_28_gram600 box27686_28_gram601
private theorem box27686_28_gram599_checked : box27686_28_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram597_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram599_run box27686_28_gram599_left_eq box27686_28_gram599_right_eq box27686_28_gram600_checked box27686_28_gram601_checked

def box27686_28_gram597 : Tree 12 := .split 6 0x984080a387a175a1a471a031 3 7 (-35888887411480) box27686_28_gram598 box27686_28_gram599
private theorem box27686_28_gram597_checked : box27686_28_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram596_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram597_run box27686_28_gram597_left_eq box27686_28_gram597_right_eq box27686_28_gram598_checked box27686_28_gram599_checked

private def box27686_28_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram596_right.bind (run row27686Orientation.signs 32 0x95629652964264a19571a47192a042706450a940974042a790a350a3a2735273a173a073a943914375a1a4715471a37153714371a03170313270a94064a5a67571a370a375a154a173a1a471a371a031))).map Grid.toRows)
private def box27686_28_gram602_run0 : Option (Grid 12) := box27686_28_gram602_run0Rows.map Grid.ofRows
private theorem box27686_28_gram602_run0_eq : (box27686_28_gram596_right.bind (run row27686Orientation.signs 32 0x95629652964264a19571a47192a042706450a940974042a790a350a3a2735273a173a073a943914375a1a4715471a37153714371a03170313270a94064a5a67571a370a375a154a173a1a471a371a031)) = box27686_28_gram602_run0 := by decide +kernel

private def box27686_28_gram602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram602_run0.bind (run row27686Orientation.signs 8 0x95629652964264a19571a47192a04270))).map Grid.toRows)
private def box27686_28_gram602_run32 : Option (Grid 12) := box27686_28_gram602_run32Rows.map Grid.ofRows
private theorem box27686_28_gram602_run32_eq : (box27686_28_gram602_run0.bind (run row27686Orientation.signs 8 0x95629652964264a19571a47192a04270)) = box27686_28_gram602_run32 := by decide +kernel

private theorem box27686_28_gram602_run : box27686_28_gram596_right.bind (run row27686Orientation.signs 40 0x95629652964264a19571a47192a042706450a940974042a790a350a3a2735273a173a073a943914375a1a4715471a37153714371a03170313270a94064a5a67571a370a375a154a173a1a471a371a031) = box27686_28_gram602_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x95629652964264a19571a47192a042706450a940974042a790a350a3a2735273a173a073a943914375a1a4715471a37153714371a03170313270a94064a5a67571a370a375a154a173a1a471a371a031 box27686_28_gram602_run0_eq (box27686_28_gram602_run32_eq)

def box27686_28_gram602 : Tree 12 := .close 40 0x95629652964264a19571a47192a042706450a940974042a790a350a3a2735273a173a073a943914375a1a4715471a37153714371a03170313270a94064a5a67571a370a375a154a173a1a471a371a031
private theorem box27686_28_gram602_checked : box27686_28_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram596_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram602_run (by decide +kernel)

def box27686_28_gram596 : Tree 12 := .split 18 0x5031849392838273847153719831843170314031327087a3914375a1a371437173417031 1 10 (148886190359833) box27686_28_gram597 box27686_28_gram602
private theorem box27686_28_gram596_checked : box27686_28_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram588_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram596_run box27686_28_gram596_left_eq box27686_28_gram596_right_eq box27686_28_gram597_checked box27686_28_gram602_checked

def box27686_28_gram588 : Tree 12 := .split 1 0xa931 1 7 (-100436670462334) box27686_28_gram589 box27686_28_gram596
theorem box27686_28_gram588_checked : box27686_28_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram564_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram588_run box27686_28_gram588_left_eq box27686_28_gram588_right_eq box27686_28_gram589_checked box27686_28_gram596_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
