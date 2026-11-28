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
private def box27686_28_gram2786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2732_right.bind (run row27686Orientation.signs 3 0xa2733210a351))).map Grid.toRows)
private def box27686_28_gram2786_run0 : Option (Grid 12) := box27686_28_gram2786_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2786_run0_eq : (box27686_28_gram2732_right.bind (run row27686Orientation.signs 3 0xa2733210a351)) = box27686_28_gram2786_run0 := by decide +kernel

private theorem box27686_28_gram2786_run : box27686_28_gram2732_right.bind (run row27686Orientation.signs 3 0xa2733210a351) = box27686_28_gram2786_run0 :=
  box27686_28_gram2786_run0_eq

private def box27686_28_gram2786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2786_run0 0 0 1 7 (-50995752594271) false).map Grid.toRows)
private def box27686_28_gram2786_left : Option (Grid 12) := box27686_28_gram2786_leftRows.map Grid.ofRows
private theorem box27686_28_gram2786_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2786_run0 0 0 1 7 (-50995752594271) false = box27686_28_gram2786_left := by decide +kernel

private def box27686_28_gram2786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2786_run0 0 0 1 7 (-50995752594271) true).map Grid.toRows)
private def box27686_28_gram2786_right : Option (Grid 12) := box27686_28_gram2786_rightRows.map Grid.ofRows
private theorem box27686_28_gram2786_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2786_run0 0 0 1 7 (-50995752594271) true = box27686_28_gram2786_right := by decide +kernel

private def box27686_28_gram2787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2786_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_28_gram2787_run0 : Option (Grid 12) := box27686_28_gram2787_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2787_run0_eq : (box27686_28_gram2786_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_28_gram2787_run0 := by decide +kernel

private theorem box27686_28_gram2787_run : box27686_28_gram2786_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_28_gram2787_run0 :=
  box27686_28_gram2787_run0_eq

private def box27686_28_gram2787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2787_run0 0 0 3 7 (103288366973610) false).map Grid.toRows)
private def box27686_28_gram2787_left : Option (Grid 12) := box27686_28_gram2787_leftRows.map Grid.ofRows
private theorem box27686_28_gram2787_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2787_run0 0 0 3 7 (103288366973610) false = box27686_28_gram2787_left := by decide +kernel

private def box27686_28_gram2787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2787_run0 0 0 3 7 (103288366973610) true).map Grid.toRows)
private def box27686_28_gram2787_right : Option (Grid 12) := box27686_28_gram2787_rightRows.map Grid.ofRows
private theorem box27686_28_gram2787_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2787_run0 0 0 3 7 (103288366973610) true = box27686_28_gram2787_right := by decide +kernel

private theorem box27686_28_gram2788_run : box27686_28_gram2787_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2787_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2787_left

private def box27686_28_gram2788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2787_left 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram2788_left : Option (Grid 12) := box27686_28_gram2788_leftRows.map Grid.ofRows
private theorem box27686_28_gram2788_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2787_left 0 0 1 10 (152780222060810) false = box27686_28_gram2788_left := by decide +kernel

private def box27686_28_gram2788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2787_left 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram2788_right : Option (Grid 12) := box27686_28_gram2788_rightRows.map Grid.ofRows
private theorem box27686_28_gram2788_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2787_left 0 0 1 10 (152780222060810) true = box27686_28_gram2788_right := by decide +kernel

private def box27686_28_gram2789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2788_left.bind (run row27686Orientation.signs 2 0x507375a1))).map Grid.toRows)
private def box27686_28_gram2789_run0 : Option (Grid 12) := box27686_28_gram2789_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2789_run0_eq : (box27686_28_gram2788_left.bind (run row27686Orientation.signs 2 0x507375a1)) = box27686_28_gram2789_run0 := by decide +kernel

private theorem box27686_28_gram2789_run : box27686_28_gram2788_left.bind (run row27686Orientation.signs 2 0x507375a1) = box27686_28_gram2789_run0 :=
  box27686_28_gram2789_run0_eq

private def box27686_28_gram2789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2789_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2789_left : Option (Grid 12) := box27686_28_gram2789_leftRows.map Grid.ofRows
private theorem box27686_28_gram2789_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2789_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram2789_left := by decide +kernel

private def box27686_28_gram2789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2789_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2789_right : Option (Grid 12) := box27686_28_gram2789_rightRows.map Grid.ofRows
private theorem box27686_28_gram2789_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2789_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram2789_right := by decide +kernel

private def box27686_28_gram2790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2789_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a5a67596758193a6718621762182a032a0984086b996756175819380739571a271403176219840213084a732a761a587a380739753a6537653954391436352a35143515431403132705230632043a732a7a3756075527354715371a3514351a051705195415031327032a775a1a4715471a371537175317031))).map Grid.toRows)
private def box27686_28_gram2790_run0 : Option (Grid 12) := box27686_28_gram2790_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2790_run0_eq : (box27686_28_gram2789_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a5a67596758193a6718621762182a032a0984086b996756175819380739571a271403176219840213084a732a761a587a380739753a6537653954391436352a35143515431403132705230632043a732a7a3756075527354715371a3514351a051705195415031327032a775a1a4715471a371537175317031)) = box27686_28_gram2790_run0 := by decide +kernel

private def box27686_28_gram2790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2790_run0.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a5a67596758193a6718621762182a032a0984086b996756175819380739571a271403176219840213084a732a761a587a380739753a6537653))).map Grid.toRows)
private def box27686_28_gram2790_run32 : Option (Grid 12) := box27686_28_gram2790_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2790_run32_eq : (box27686_28_gram2790_run0.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a5a67596758193a6718621762182a032a0984086b996756175819380739571a271403176219840213084a732a761a587a380739753a6537653)) = box27686_28_gram2790_run32 := by decide +kernel

private def box27686_28_gram2790_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2790_run32.bind (run row27686Orientation.signs 4 0xa283a273a3828261))).map Grid.toRows)
private def box27686_28_gram2790_run64 : Option (Grid 12) := box27686_28_gram2790_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2790_run64_eq : (box27686_28_gram2790_run32.bind (run row27686Orientation.signs 4 0xa283a273a3828261)) = box27686_28_gram2790_run64 := by decide +kernel

private theorem box27686_28_gram2790_run : box27686_28_gram2789_left.bind (run row27686Orientation.signs 68 0xa283a273a382826186b996b898b661a5a67596758193a6718621762182a032a0984086b996756175819380739571a271403176219840213084a732a761a587a380739753a6537653954391436352a35143515431403132705230632043a732a7a3756075527354715371a3514351a051705195415031327032a775a1a4715471a371537175317031) = box27686_28_gram2790_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xa283a273a382826186b996b898b661a5a67596758193a6718621762182a032a0984086b996756175819380739571a271403176219840213084a732a761a587a380739753a6537653954391436352a35143515431403132705230632043a732a7a3756075527354715371a3514351a051705195415031327032a775a1a4715471a371537175317031 box27686_28_gram2790_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xa283a273a382826186b996b898b661a5a67596758193a6718621762182a032a0984086b996756175819380739571a271403176219840213084a732a761a587a380739753a6537653 box27686_28_gram2790_run32_eq (box27686_28_gram2790_run64_eq))

def box27686_28_gram2790 : Tree 12 := .close 68 0xa283a273a382826186b996b898b661a5a67596758193a6718621762182a032a0984086b996756175819380739571a271403176219840213084a732a761a587a380739753a6537653954391436352a35143515431403132705230632043a732a7a3756075527354715371a3514351a051705195415031327032a775a1a4715471a371537175317031
private theorem box27686_28_gram2790_checked : box27686_28_gram2790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2789_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2790_run (by decide +kernel)

private def box27686_28_gram2791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2789_right.bind (run row27686Orientation.signs 24 0x61a5a62161a5a62161a5a62161a5213070a2a271a0515031327021306320537170515031327032a775a1a37153717031))).map Grid.toRows)
private def box27686_28_gram2791_run0 : Option (Grid 12) := box27686_28_gram2791_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2791_run0_eq : (box27686_28_gram2789_right.bind (run row27686Orientation.signs 24 0x61a5a62161a5a62161a5a62161a5213070a2a271a0515031327021306320537170515031327032a775a1a37153717031)) = box27686_28_gram2791_run0 := by decide +kernel

private theorem box27686_28_gram2791_run : box27686_28_gram2789_right.bind (run row27686Orientation.signs 24 0x61a5a62161a5a62161a5a62161a5213070a2a271a0515031327021306320537170515031327032a775a1a37153717031) = box27686_28_gram2791_run0 :=
  box27686_28_gram2791_run0_eq

private def box27686_28_gram2791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2791_run0 0 0 3 7 (97407459372753) false).map Grid.toRows)
private def box27686_28_gram2791_left : Option (Grid 12) := box27686_28_gram2791_leftRows.map Grid.ofRows
private theorem box27686_28_gram2791_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2791_run0 0 0 3 7 (97407459372753) false = box27686_28_gram2791_left := by decide +kernel

private def box27686_28_gram2791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2791_run0 0 0 3 7 (97407459372753) true).map Grid.toRows)
private def box27686_28_gram2791_right : Option (Grid 12) := box27686_28_gram2791_rightRows.map Grid.ofRows
private theorem box27686_28_gram2791_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2791_run0 0 0 3 7 (97407459372753) true = box27686_28_gram2791_right := by decide +kernel

private def box27686_28_gram2792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2791_left.bind (run row27686Orientation.signs 32 0x81b6b17661a586a3b193b78386739143a372a6716371a621762163212130321021a7b3a661a5637587a3a273a372a671a2713271a62176216321213032a761a5a671a371437176213270))).map Grid.toRows)
private def box27686_28_gram2792_run0 : Option (Grid 12) := box27686_28_gram2792_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2792_run0_eq : (box27686_28_gram2791_left.bind (run row27686Orientation.signs 32 0x81b6b17661a586a3b193b78386739143a372a6716371a621762163212130321021a7b3a661a5637587a3a273a372a671a2713271a62176216321213032a761a5a671a371437176213270)) = box27686_28_gram2792_run0 := by decide +kernel

private def box27686_28_gram2792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2792_run0.bind (run row27686Orientation.signs 5 0x81b6b17661a586a3b193))).map Grid.toRows)
private def box27686_28_gram2792_run32 : Option (Grid 12) := box27686_28_gram2792_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2792_run32_eq : (box27686_28_gram2792_run0.bind (run row27686Orientation.signs 5 0x81b6b17661a586a3b193)) = box27686_28_gram2792_run32 := by decide +kernel

private theorem box27686_28_gram2792_run : box27686_28_gram2791_left.bind (run row27686Orientation.signs 37 0x81b6b17661a586a3b193b78386739143a372a6716371a621762163212130321021a7b3a661a5637587a3a273a372a671a2713271a62176216321213032a761a5a671a371437176213270) = box27686_28_gram2792_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x81b6b17661a586a3b193b78386739143a372a6716371a621762163212130321021a7b3a661a5637587a3a273a372a671a2713271a62176216321213032a761a5a671a371437176213270 box27686_28_gram2792_run0_eq (box27686_28_gram2792_run32_eq)

def box27686_28_gram2792 : Tree 12 := .close 37 0x81b6b17661a586a3b193b78386739143a372a6716371a621762163212130321021a7b3a661a5637587a3a273a372a671a2713271a62176216321213032a761a5a671a371437176213270
private theorem box27686_28_gram2792_checked : box27686_28_gram2792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2791_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2792_run (by decide +kernel)

private def box27686_28_gram2793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2791_right.bind (run row27686Orientation.signs 8 0x312021a7a273a3723271213032a7a371))).map Grid.toRows)
private def box27686_28_gram2793_run0 : Option (Grid 12) := box27686_28_gram2793_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2793_run0_eq : (box27686_28_gram2791_right.bind (run row27686Orientation.signs 8 0x312021a7a273a3723271213032a7a371)) = box27686_28_gram2793_run0 := by decide +kernel

private theorem box27686_28_gram2793_run : box27686_28_gram2791_right.bind (run row27686Orientation.signs 8 0x312021a7a273a3723271213032a7a371) = box27686_28_gram2793_run0 :=
  box27686_28_gram2793_run0_eq

def box27686_28_gram2793 : Tree 12 := .close 8 0x312021a7a273a3723271213032a7a371
private theorem box27686_28_gram2793_checked : box27686_28_gram2793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2791_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2793_run (by decide +kernel)

def box27686_28_gram2791 : Tree 12 := .split 24 0x61a5a62161a5a62161a5a62161a5213070a2a271a0515031327021306320537170515031327032a775a1a37153717031 3 7 (97407459372753) box27686_28_gram2792 box27686_28_gram2793
private theorem box27686_28_gram2791_checked : box27686_28_gram2791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2789_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2791_run box27686_28_gram2791_left_eq box27686_28_gram2791_right_eq box27686_28_gram2792_checked box27686_28_gram2793_checked

def box27686_28_gram2789 : Tree 12 := .split 2 0x507375a1 1 7 (-62104447762052) box27686_28_gram2790 box27686_28_gram2791
private theorem box27686_28_gram2789_checked : box27686_28_gram2789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2788_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2789_run box27686_28_gram2789_left_eq box27686_28_gram2789_right_eq box27686_28_gram2790_checked box27686_28_gram2791_checked

private def box27686_28_gram2794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2788_right.bind (run row27686Orientation.signs 18 0x32a032a7a27332a032a7a27332a0a271a351a051503150735371213032a7a27375a1a351))).map Grid.toRows)
private def box27686_28_gram2794_run0 : Option (Grid 12) := box27686_28_gram2794_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2794_run0_eq : (box27686_28_gram2788_right.bind (run row27686Orientation.signs 18 0x32a032a7a27332a032a7a27332a0a271a351a051503150735371213032a7a27375a1a351)) = box27686_28_gram2794_run0 := by decide +kernel

private theorem box27686_28_gram2794_run : box27686_28_gram2788_right.bind (run row27686Orientation.signs 18 0x32a032a7a27332a032a7a27332a0a271a351a051503150735371213032a7a27375a1a351) = box27686_28_gram2794_run0 :=
  box27686_28_gram2794_run0_eq

private def box27686_28_gram2794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2794_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2794_left : Option (Grid 12) := box27686_28_gram2794_leftRows.map Grid.ofRows
private theorem box27686_28_gram2794_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2794_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram2794_left := by decide +kernel

private def box27686_28_gram2794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2794_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2794_right : Option (Grid 12) := box27686_28_gram2794_rightRows.map Grid.ofRows
private theorem box27686_28_gram2794_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2794_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram2794_right := by decide +kernel

private def box27686_28_gram2795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2794_left.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_28_gram2795_run0 : Option (Grid 12) := box27686_28_gram2795_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2795_run0_eq : (box27686_28_gram2794_left.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_28_gram2795_run0 := by decide +kernel

private theorem box27686_28_gram2795_run : box27686_28_gram2794_left.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_28_gram2795_run0 :=
  box27686_28_gram2795_run0_eq

def box27686_28_gram2795 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_28_gram2795_checked : box27686_28_gram2795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2794_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2795_run (by decide +kernel)

private def box27686_28_gram2796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2794_right.bind (run row27686Orientation.signs 9 0x321032a721a7a273a372a371a27132712130))).map Grid.toRows)
private def box27686_28_gram2796_run0 : Option (Grid 12) := box27686_28_gram2796_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2796_run0_eq : (box27686_28_gram2794_right.bind (run row27686Orientation.signs 9 0x321032a721a7a273a372a371a27132712130)) = box27686_28_gram2796_run0 := by decide +kernel

private theorem box27686_28_gram2796_run : box27686_28_gram2794_right.bind (run row27686Orientation.signs 9 0x321032a721a7a273a372a371a27132712130) = box27686_28_gram2796_run0 :=
  box27686_28_gram2796_run0_eq

def box27686_28_gram2796 : Tree 12 := .close 9 0x321032a721a7a273a372a371a27132712130
private theorem box27686_28_gram2796_checked : box27686_28_gram2796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2794_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2796_run (by decide +kernel)

def box27686_28_gram2794 : Tree 12 := .split 18 0x32a032a7a27332a032a7a27332a0a271a351a051503150735371213032a7a27375a1a351 1 7 (-62104447762052) box27686_28_gram2795 box27686_28_gram2796
private theorem box27686_28_gram2794_checked : box27686_28_gram2794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2788_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2794_run box27686_28_gram2794_left_eq box27686_28_gram2794_right_eq box27686_28_gram2795_checked box27686_28_gram2796_checked

def box27686_28_gram2788 : Tree 12 := .split 0 0x0 1 10 (152780222060810) box27686_28_gram2789 box27686_28_gram2794
private theorem box27686_28_gram2788_checked : box27686_28_gram2788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2787_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2788_run box27686_28_gram2788_left_eq box27686_28_gram2788_right_eq box27686_28_gram2789_checked box27686_28_gram2794_checked

private def box27686_28_gram2797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2787_right.bind (run row27686Orientation.signs 14 0x523160212130321021303210213032a7a35195419173507353717531))).map Grid.toRows)
private def box27686_28_gram2797_run0 : Option (Grid 12) := box27686_28_gram2797_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2797_run0_eq : (box27686_28_gram2787_right.bind (run row27686Orientation.signs 14 0x523160212130321021303210213032a7a35195419173507353717531)) = box27686_28_gram2797_run0 := by decide +kernel

private theorem box27686_28_gram2797_run : box27686_28_gram2787_right.bind (run row27686Orientation.signs 14 0x523160212130321021303210213032a7a35195419173507353717531) = box27686_28_gram2797_run0 :=
  box27686_28_gram2797_run0_eq

private def box27686_28_gram2797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2797_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram2797_left : Option (Grid 12) := box27686_28_gram2797_leftRows.map Grid.ofRows
private theorem box27686_28_gram2797_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2797_run0 0 0 1 10 (152780222060810) false = box27686_28_gram2797_left := by decide +kernel

private def box27686_28_gram2797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2797_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram2797_right : Option (Grid 12) := box27686_28_gram2797_rightRows.map Grid.ofRows
private theorem box27686_28_gram2797_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2797_run0 0 0 1 10 (152780222060810) true = box27686_28_gram2797_right := by decide +kernel

private def box27686_28_gram2798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2797_left.bind (run row27686Orientation.signs 32 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a38073a3727032a671963186217621632198a082a032a0a9409540213086b996b898b661a587a3a0738073a3727032a6719571a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a07380739753a3727032a671a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a0738073a3727032a671a271a451635154314031762132a0213043a761a587a3a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a02130321032a761a5a671a271a3514351a0515031762121303210617554715371762132a77653615275a152a142a1a471a271a3516320))).map Grid.toRows)
private def box27686_28_gram2798_run0 : Option (Grid 12) := box27686_28_gram2798_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2798_run0_eq : (box27686_28_gram2797_left.bind (run row27686Orientation.signs 32 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a38073a3727032a671963186217621632198a082a032a0a9409540213086b996b898b661a587a3a0738073a3727032a6719571a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a07380739753a3727032a671a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a0738073a3727032a671a271a451635154314031762132a0213043a761a587a3a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a02130321032a761a5a671a271a3514351a0515031762121303210617554715371762132a77653615275a152a142a1a471a271a3516320)) = box27686_28_gram2798_run0 := by decide +kernel

private def box27686_28_gram2798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2798_run0.bind (run row27686Orientation.signs 32 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a38073a3727032a671963186217621632198a082a032a0a9409540213086b996b898b661a587a3a0738073a3727032a6719571a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a07380739753a3727032a671a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a0738073a3727032a671a271a451635154314031762132a0213043a761a587a3a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a0213061a5a073a372))).map Grid.toRows)
private def box27686_28_gram2798_run32 : Option (Grid 12) := box27686_28_gram2798_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2798_run32_eq : (box27686_28_gram2798_run0.bind (run row27686Orientation.signs 32 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a38073a3727032a671963186217621632198a082a032a0a9409540213086b996b898b661a587a3a0738073a3727032a6719571a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a07380739753a3727032a671a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a0738073a3727032a671a271a451635154314031762132a0213043a761a587a3a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a0213061a5a073a372)) = box27686_28_gram2798_run32 := by decide +kernel

private def box27686_28_gram2798_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2798_run32.bind (run row27686Orientation.signs 32 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a38073a3727032a671963186217621632198a082a032a0a9409540213086b996b898b661a587a3a0738073a3727032a6719571a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a07380739753a3727032a671a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a0738073a3727032))).map Grid.toRows)
private def box27686_28_gram2798_run64 : Option (Grid 12) := box27686_28_gram2798_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2798_run64_eq : (box27686_28_gram2798_run32.bind (run row27686Orientation.signs 32 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a38073a3727032a671963186217621632198a082a032a0a9409540213086b996b898b661a587a3a0738073a3727032a6719571a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a07380739753a3727032a671a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a0738073a3727032)) = box27686_28_gram2798_run64 := by decide +kernel

private def box27686_28_gram2798_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2798_run64.bind (run row27686Orientation.signs 32 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a38073a3727032a671963186217621632198a082a032a0a9409540213086b996b898b661a587a3a0738073a3727032a6719571a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a07380739753a3727032a671a271a451635196315431403186217621632198a082a032a0a9402130))).map Grid.toRows)
private def box27686_28_gram2798_run96 : Option (Grid 12) := box27686_28_gram2798_run96Rows.map Grid.ofRows
private theorem box27686_28_gram2798_run96_eq : (box27686_28_gram2798_run64.bind (run row27686Orientation.signs 32 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a38073a3727032a671963186217621632198a082a032a0a9409540213086b996b898b661a587a3a0738073a3727032a6719571a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a07380739753a3727032a671a271a451635196315431403186217621632198a082a032a0a9402130)) = box27686_28_gram2798_run96 := by decide +kernel

private def box27686_28_gram2798_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2798_run96.bind (run row27686Orientation.signs 32 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a38073a3727032a671963186217621632198a082a032a0a9409540213086b996b898b661a587a3a0738073a3727032a6719571a271a45163519631543140318621))).map Grid.toRows)
private def box27686_28_gram2798_run128 : Option (Grid 12) := box27686_28_gram2798_run128Rows.map Grid.ofRows
private theorem box27686_28_gram2798_run128_eq : (box27686_28_gram2798_run96.bind (run row27686Orientation.signs 32 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a38073a3727032a671963186217621632198a082a032a0a9409540213086b996b898b661a587a3a0738073a3727032a6719571a271a45163519631543140318621)) = box27686_28_gram2798_run128 := by decide +kernel

private def box27686_28_gram2798_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2798_run128.bind (run row27686Orientation.signs 19 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a3))).map Grid.toRows)
private def box27686_28_gram2798_run160 : Option (Grid 12) := box27686_28_gram2798_run160Rows.map Grid.ofRows
private theorem box27686_28_gram2798_run160_eq : (box27686_28_gram2798_run128.bind (run row27686Orientation.signs 19 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a3)) = box27686_28_gram2798_run160 := by decide +kernel

private theorem box27686_28_gram2798_run : box27686_28_gram2797_left.bind (run row27686Orientation.signs 179 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a38073a3727032a671963186217621632198a082a032a0a9409540213086b996b898b661a587a3a0738073a3727032a6719571a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a07380739753a3727032a671a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a0738073a3727032a671a271a451635154314031762132a0213043a761a587a3a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a02130321032a761a5a671a271a3514351a0515031762121303210617554715371762132a77653615275a152a142a1a471a271a3516320) = box27686_28_gram2798_run160 :=
  run_from_eq row27686Orientation.signs 32 147 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a38073a3727032a671963186217621632198a082a032a0a9409540213086b996b898b661a587a3a0738073a3727032a6719571a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a07380739753a3727032a671a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a0738073a3727032a671a271a451635154314031762132a0213043a761a587a3a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a02130321032a761a5a671a271a3514351a0515031762121303210617554715371762132a77653615275a152a142a1a471a271a3516320 box27686_28_gram2798_run0_eq (run_from_eq row27686Orientation.signs 32 115 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a38073a3727032a671963186217621632198a082a032a0a9409540213086b996b898b661a587a3a0738073a3727032a6719571a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a07380739753a3727032a671a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a0738073a3727032a671a271a451635154314031762132a0213043a761a587a3a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a0213061a5a073a372 box27686_28_gram2798_run32_eq (run_from_eq row27686Orientation.signs 32 83 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a38073a3727032a671963186217621632198a082a032a0a9409540213086b996b898b661a587a3a0738073a3727032a6719571a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a07380739753a3727032a671a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a0738073a3727032 box27686_28_gram2798_run64_eq (run_from_eq row27686Orientation.signs 32 51 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a38073a3727032a671963186217621632198a082a032a0a9409540213086b996b898b661a587a3a0738073a3727032a6719571a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a07380739753a3727032a671a271a451635196315431403186217621632198a082a032a0a9402130 box27686_28_gram2798_run96_eq (run_from_eq row27686Orientation.signs 32 19 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a38073a3727032a671963186217621632198a082a032a0a9409540213086b996b898b661a587a3a0738073a3727032a6719571a271a45163519631543140318621 box27686_28_gram2798_run128_eq (box27686_28_gram2798_run160_eq)))))

private def box27686_28_gram2798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2798_run160 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2798_left : Option (Grid 12) := box27686_28_gram2798_leftRows.map Grid.ofRows
private theorem box27686_28_gram2798_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2798_run160 0 0 1 7 (-62104447762052) false = box27686_28_gram2798_left := by decide +kernel

private def box27686_28_gram2798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2798_run160 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2798_right : Option (Grid 12) := box27686_28_gram2798_rightRows.map Grid.ofRows
private theorem box27686_28_gram2798_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2798_run160 0 0 1 7 (-62104447762052) true = box27686_28_gram2798_right := by decide +kernel

private def box27686_28_gram2799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2798_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_28_gram2799_run0 : Option (Grid 12) := box27686_28_gram2799_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2799_run0_eq : (box27686_28_gram2798_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_28_gram2799_run0 := by decide +kernel

private theorem box27686_28_gram2799_run : box27686_28_gram2798_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_28_gram2799_run0 :=
  box27686_28_gram2799_run0_eq

def box27686_28_gram2799 : Tree 12 := .close 2 0xa7517531
private theorem box27686_28_gram2799_checked : box27686_28_gram2799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2798_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2799_run (by decide +kernel)

private def box27686_28_gram2800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2798_right.bind (run row27686Orientation.signs 19 0x409884a798b687a3908380a2a382a472a3729671a2714271876182618621762198a082a0a980))).map Grid.toRows)
private def box27686_28_gram2800_run0 : Option (Grid 12) := box27686_28_gram2800_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2800_run0_eq : (box27686_28_gram2798_right.bind (run row27686Orientation.signs 19 0x409884a798b687a3908380a2a382a472a3729671a2714271876182618621762198a082a0a980)) = box27686_28_gram2800_run0 := by decide +kernel

private theorem box27686_28_gram2800_run : box27686_28_gram2798_right.bind (run row27686Orientation.signs 19 0x409884a798b687a3908380a2a382a472a3729671a2714271876182618621762198a082a0a980) = box27686_28_gram2800_run0 :=
  box27686_28_gram2800_run0_eq

def box27686_28_gram2800 : Tree 12 := .close 19 0x409884a798b687a3908380a2a382a472a3729671a2714271876182618621762198a082a0a980
private theorem box27686_28_gram2800_checked : box27686_28_gram2800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2798_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2800_run (by decide +kernel)

def box27686_28_gram2798 : Tree 12 := .split 179 0x86b996b842a798b6819380739753914396318621632198a082a0213086b996b898b661a587a38073a3727032a671963186217621632198a082a032a0a9409540213086b996b898b661a587a3a0738073a3727032a6719571a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a07380739753a3727032a671a271a451635196315431403186217621632198a082a032a0a940213086b943a798b661a587a3a0738073a3727032a671a271a451635196315431403186217621632198a082a032a0a940213043a761a587a382a3a0738073a3727032a671a271a451635154314031762132a0213043a761a587a3a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a0213061a5a073a3727032a671a271762132a02130321032a761a5a671a271a3514351a0515031762121303210617554715371762132a77653615275a152a142a1a471a271a3516320 1 7 (-62104447762052) box27686_28_gram2799 box27686_28_gram2800
private theorem box27686_28_gram2798_checked : box27686_28_gram2798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2797_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2798_run box27686_28_gram2798_left_eq box27686_28_gram2798_right_eq box27686_28_gram2799_checked box27686_28_gram2800_checked

private def box27686_28_gram2801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2797_right.bind (run row27686Orientation.signs 4 0xa17575a1753171a5))).map Grid.toRows)
private def box27686_28_gram2801_run0 : Option (Grid 12) := box27686_28_gram2801_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2801_run0_eq : (box27686_28_gram2797_right.bind (run row27686Orientation.signs 4 0xa17575a1753171a5)) = box27686_28_gram2801_run0 := by decide +kernel

private theorem box27686_28_gram2801_run : box27686_28_gram2797_right.bind (run row27686Orientation.signs 4 0xa17575a1753171a5) = box27686_28_gram2801_run0 :=
  box27686_28_gram2801_run0_eq

def box27686_28_gram2801 : Tree 12 := .close 4 0xa17575a1753171a5
private theorem box27686_28_gram2801_checked : box27686_28_gram2801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2797_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2801_run (by decide +kernel)

def box27686_28_gram2797 : Tree 12 := .split 14 0x523160212130321021303210213032a7a35195419173507353717531 1 10 (152780222060810) box27686_28_gram2798 box27686_28_gram2801
private theorem box27686_28_gram2797_checked : box27686_28_gram2797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2787_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2797_run box27686_28_gram2797_left_eq box27686_28_gram2797_right_eq box27686_28_gram2798_checked box27686_28_gram2801_checked

def box27686_28_gram2787 : Tree 12 := .split 1 0x75a1 3 7 (103288366973610) box27686_28_gram2788 box27686_28_gram2797
private theorem box27686_28_gram2787_checked : box27686_28_gram2787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2786_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2787_run box27686_28_gram2787_left_eq box27686_28_gram2787_right_eq box27686_28_gram2788_checked box27686_28_gram2797_checked

private def box27686_28_gram2802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2786_right.bind (run row27686Orientation.signs 8 0x32102130321021303210213032a7a371))).map Grid.toRows)
private def box27686_28_gram2802_run0 : Option (Grid 12) := box27686_28_gram2802_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2802_run0_eq : (box27686_28_gram2786_right.bind (run row27686Orientation.signs 8 0x32102130321021303210213032a7a371)) = box27686_28_gram2802_run0 := by decide +kernel

private theorem box27686_28_gram2802_run : box27686_28_gram2786_right.bind (run row27686Orientation.signs 8 0x32102130321021303210213032a7a371) = box27686_28_gram2802_run0 :=
  box27686_28_gram2802_run0_eq

private def box27686_28_gram2802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2802_run0 0 0 3 7 (103288366973610) false).map Grid.toRows)
private def box27686_28_gram2802_left : Option (Grid 12) := box27686_28_gram2802_leftRows.map Grid.ofRows
private theorem box27686_28_gram2802_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2802_run0 0 0 3 7 (103288366973610) false = box27686_28_gram2802_left := by decide +kernel

private def box27686_28_gram2802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2802_run0 0 0 3 7 (103288366973610) true).map Grid.toRows)
private def box27686_28_gram2802_right : Option (Grid 12) := box27686_28_gram2802_rightRows.map Grid.ofRows
private theorem box27686_28_gram2802_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2802_run0 0 0 3 7 (103288366973610) true = box27686_28_gram2802_right := by decide +kernel

private def box27686_28_gram2803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2802_left.bind (run row27686Orientation.signs 19 0x321032a721a7a273a372a3212130321021a7a27332712130321021a7a2733271213032a7a371))).map Grid.toRows)
private def box27686_28_gram2803_run0 : Option (Grid 12) := box27686_28_gram2803_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2803_run0_eq : (box27686_28_gram2802_left.bind (run row27686Orientation.signs 19 0x321032a721a7a273a372a3212130321021a7a27332712130321021a7a2733271213032a7a371)) = box27686_28_gram2803_run0 := by decide +kernel

private theorem box27686_28_gram2803_run : box27686_28_gram2802_left.bind (run row27686Orientation.signs 19 0x321032a721a7a273a372a3212130321021a7a27332712130321021a7a2733271213032a7a371) = box27686_28_gram2803_run0 :=
  box27686_28_gram2803_run0_eq

def box27686_28_gram2803 : Tree 12 := .close 19 0x321032a721a7a273a372a3212130321021a7a27332712130321021a7a2733271213032a7a371
private theorem box27686_28_gram2803_checked : box27686_28_gram2803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2802_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2803_run (by decide +kernel)

private def box27686_28_gram2804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2802_right.bind (run row27686Orientation.signs 13 0x21a7a273a3722130321021a7a273a372a2713271213032a7a371))).map Grid.toRows)
private def box27686_28_gram2804_run0 : Option (Grid 12) := box27686_28_gram2804_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2804_run0_eq : (box27686_28_gram2802_right.bind (run row27686Orientation.signs 13 0x21a7a273a3722130321021a7a273a372a2713271213032a7a371)) = box27686_28_gram2804_run0 := by decide +kernel

private theorem box27686_28_gram2804_run : box27686_28_gram2802_right.bind (run row27686Orientation.signs 13 0x21a7a273a3722130321021a7a273a372a2713271213032a7a371) = box27686_28_gram2804_run0 :=
  box27686_28_gram2804_run0_eq

def box27686_28_gram2804 : Tree 12 := .close 13 0x21a7a273a3722130321021a7a273a372a2713271213032a7a371
private theorem box27686_28_gram2804_checked : box27686_28_gram2804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2802_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2804_run (by decide +kernel)

def box27686_28_gram2802 : Tree 12 := .split 8 0x32102130321021303210213032a7a371 3 7 (103288366973610) box27686_28_gram2803 box27686_28_gram2804
private theorem box27686_28_gram2802_checked : box27686_28_gram2802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2786_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2802_run box27686_28_gram2802_left_eq box27686_28_gram2802_right_eq box27686_28_gram2803_checked box27686_28_gram2804_checked

def box27686_28_gram2786 : Tree 12 := .split 3 0xa2733210a351 1 7 (-50995752594271) box27686_28_gram2787 box27686_28_gram2802
theorem box27686_28_gram2786_checked : box27686_28_gram2786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2732_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2786_run box27686_28_gram2786_left_eq box27686_28_gram2786_right_eq box27686_28_gram2787_checked box27686_28_gram2802_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
