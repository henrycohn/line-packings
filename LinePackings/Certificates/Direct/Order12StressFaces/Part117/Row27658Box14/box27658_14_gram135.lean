module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.Bounds

/-! # Gram checks for row 27658 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram121_right.bind (run row27658Orientation.signs 16 0x32105071213032105074b283b083807386725471827140714251327021707310))).map Grid.toRows)
private def box27658_14_gram135_run0 : Option (Grid 12) := box27658_14_gram135_run0Rows.map Grid.ofRows
private theorem box27658_14_gram135_run0_eq : (box27658_14_gram121_right.bind (run row27658Orientation.signs 16 0x32105071213032105074b283b083807386725471827140714251327021707310)) = box27658_14_gram135_run0 := by decide +kernel

private theorem box27658_14_gram135_run : box27658_14_gram121_right.bind (run row27658Orientation.signs 16 0x32105071213032105074b283b083807386725471827140714251327021707310) = box27658_14_gram135_run0 :=
  box27658_14_gram135_run0_eq

private def box27658_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram135_run0 0 0 0 7 (81973658304862) false).map Grid.toRows)
private def box27658_14_gram135_left : Option (Grid 12) := box27658_14_gram135_leftRows.map Grid.ofRows
private theorem box27658_14_gram135_left_eq : splitChild? row27658Orientation.signs box27658_14_gram135_run0 0 0 0 7 (81973658304862) false = box27658_14_gram135_left := by decide +kernel

private def box27658_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram135_run0 0 0 0 7 (81973658304862) true).map Grid.toRows)
private def box27658_14_gram135_right : Option (Grid 12) := box27658_14_gram135_rightRows.map Grid.ofRows
private theorem box27658_14_gram135_right_eq : splitChild? row27658Orientation.signs box27658_14_gram135_run0 0 0 0 7 (81973658304862) true = box27658_14_gram135_right := by decide +kernel

private def box27658_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram135_left.bind (run row27658Orientation.signs 32 0x84b282b1b2818471827142717130213073203210b296b18492538132b681827186215321b6908470b170954071302130732052103210b084957382738173807361526052613252715071405150213270217073207310))).map Grid.toRows)
private def box27658_14_gram136_run0 : Option (Grid 12) := box27658_14_gram136_run0Rows.map Grid.ofRows
private theorem box27658_14_gram136_run0_eq : (box27658_14_gram135_left.bind (run row27658Orientation.signs 32 0x84b282b1b2818471827142717130213073203210b296b18492538132b681827186215321b6908470b170954071302130732052103210b084957382738173807361526052613252715071405150213270217073207310)) = box27658_14_gram136_run0 := by decide +kernel

private def box27658_14_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram136_run0.bind (run row27658Orientation.signs 11 0x84b282b1b2818471827142717130213073203210b296))).map Grid.toRows)
private def box27658_14_gram136_run32 : Option (Grid 12) := box27658_14_gram136_run32Rows.map Grid.ofRows
private theorem box27658_14_gram136_run32_eq : (box27658_14_gram136_run0.bind (run row27658Orientation.signs 11 0x84b282b1b2818471827142717130213073203210b296)) = box27658_14_gram136_run32 := by decide +kernel

private theorem box27658_14_gram136_run : box27658_14_gram135_left.bind (run row27658Orientation.signs 43 0x84b282b1b2818471827142717130213073203210b296b18492538132b681827186215321b6908470b170954071302130732052103210b084957382738173807361526052613252715071405150213270217073207310) = box27658_14_gram136_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0x84b282b1b2818471827142717130213073203210b296b18492538132b681827186215321b6908470b170954071302130732052103210b084957382738173807361526052613252715071405150213270217073207310 box27658_14_gram136_run0_eq (box27658_14_gram136_run32_eq)

def box27658_14_gram136 : Tree 12 := .close 43 0x84b282b1b2818471827142717130213073203210b296b18492538132b681827186215321b6908470b170954071302130732052103210b084957382738173807361526052613252715071405150213270217073207310
private theorem box27658_14_gram136_checked : box27658_14_gram136.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram135_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram136_run (by decide +kernel)

private def box27658_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram135_right.bind (run row27658Orientation.signs 1 0x3270))).map Grid.toRows)
private def box27658_14_gram137_run0 : Option (Grid 12) := box27658_14_gram137_run0Rows.map Grid.ofRows
private theorem box27658_14_gram137_run0_eq : (box27658_14_gram135_right.bind (run row27658Orientation.signs 1 0x3270)) = box27658_14_gram137_run0 := by decide +kernel

private theorem box27658_14_gram137_run : box27658_14_gram135_right.bind (run row27658Orientation.signs 1 0x3270) = box27658_14_gram137_run0 :=
  box27658_14_gram137_run0_eq

private def box27658_14_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram137_run0 0 0 1 7 (-77171380648654) false).map Grid.toRows)
private def box27658_14_gram137_left : Option (Grid 12) := box27658_14_gram137_leftRows.map Grid.ofRows
private theorem box27658_14_gram137_left_eq : splitChild? row27658Orientation.signs box27658_14_gram137_run0 0 0 1 7 (-77171380648654) false = box27658_14_gram137_left := by decide +kernel

private def box27658_14_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram137_run0 0 0 1 7 (-77171380648654) true).map Grid.toRows)
private def box27658_14_gram137_right : Option (Grid 12) := box27658_14_gram137_rightRows.map Grid.ofRows
private theorem box27658_14_gram137_right_eq : splitChild? row27658Orientation.signs box27658_14_gram137_run0 0 0 1 7 (-77171380648654) true = box27658_14_gram137_right := by decide +kernel

private def box27658_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram137_left.bind (run row27658Orientation.signs 27 0xb296b621b296b284b184925381326132b28184708270b170954053103210b08480738471547182715271427180715071407121707310))).map Grid.toRows)
private def box27658_14_gram138_run0 : Option (Grid 12) := box27658_14_gram138_run0Rows.map Grid.ofRows
private theorem box27658_14_gram138_run0_eq : (box27658_14_gram137_left.bind (run row27658Orientation.signs 27 0xb296b621b296b284b184925381326132b28184708270b170954053103210b08480738471547182715271427180715071407121707310)) = box27658_14_gram138_run0 := by decide +kernel

private theorem box27658_14_gram138_run : box27658_14_gram137_left.bind (run row27658Orientation.signs 27 0xb296b621b296b284b184925381326132b28184708270b170954053103210b08480738471547182715271427180715071407121707310) = box27658_14_gram138_run0 :=
  box27658_14_gram138_run0_eq

private def box27658_14_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram138_run0 0 0 0 7 (87293187909477) false).map Grid.toRows)
private def box27658_14_gram138_left : Option (Grid 12) := box27658_14_gram138_leftRows.map Grid.ofRows
private theorem box27658_14_gram138_left_eq : splitChild? row27658Orientation.signs box27658_14_gram138_run0 0 0 0 7 (87293187909477) false = box27658_14_gram138_left := by decide +kernel

private def box27658_14_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram138_run0 0 0 0 7 (87293187909477) true).map Grid.toRows)
private def box27658_14_gram138_right : Option (Grid 12) := box27658_14_gram138_rightRows.map Grid.ofRows
private theorem box27658_14_gram138_right_eq : splitChild? row27658Orientation.signs box27658_14_gram138_run0 0 0 0 7 (87293187909477) true = box27658_14_gram138_right := by decide +kernel

private def box27658_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram138_left.bind (run row27658Orientation.signs 18 0x817484b2b482b2814271827021303210b2968073925381325271b6215321327021707310))).map Grid.toRows)
private def box27658_14_gram139_run0 : Option (Grid 12) := box27658_14_gram139_run0Rows.map Grid.ofRows
private theorem box27658_14_gram139_run0_eq : (box27658_14_gram138_left.bind (run row27658Orientation.signs 18 0x817484b2b482b2814271827021303210b2968073925381325271b6215321327021707310)) = box27658_14_gram139_run0 := by decide +kernel

private theorem box27658_14_gram139_run : box27658_14_gram138_left.bind (run row27658Orientation.signs 18 0x817484b2b482b2814271827021303210b2968073925381325271b6215321327021707310) = box27658_14_gram139_run0 :=
  box27658_14_gram139_run0_eq

def box27658_14_gram139 : Tree 12 := .close 18 0x817484b2b482b2814271827021303210b2968073925381325271b6215321327021707310
private theorem box27658_14_gram139_checked : box27658_14_gram139.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram138_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram139_run (by decide +kernel)

private def box27658_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram138_right.bind (run row27658Orientation.signs 26 0x807484b2807282b1b281b296b18492538132b62184708270954053103210b1848073813252714271807150714071327021707310))).map Grid.toRows)
private def box27658_14_gram140_run0 : Option (Grid 12) := box27658_14_gram140_run0Rows.map Grid.ofRows
private theorem box27658_14_gram140_run0_eq : (box27658_14_gram138_right.bind (run row27658Orientation.signs 26 0x807484b2807282b1b281b296b18492538132b62184708270954053103210b1848073813252714271807150714071327021707310)) = box27658_14_gram140_run0 := by decide +kernel

private theorem box27658_14_gram140_run : box27658_14_gram138_right.bind (run row27658Orientation.signs 26 0x807484b2807282b1b281b296b18492538132b62184708270954053103210b1848073813252714271807150714071327021707310) = box27658_14_gram140_run0 :=
  box27658_14_gram140_run0_eq

def box27658_14_gram140 : Tree 12 := .close 26 0x807484b2807282b1b281b296b18492538132b62184708270954053103210b1848073813252714271807150714071327021707310
private theorem box27658_14_gram140_checked : box27658_14_gram140.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram138_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram140_run (by decide +kernel)

def box27658_14_gram138 : Tree 12 := .split 27 0xb296b621b296b284b184925381326132b28184708270b170954053103210b08480738471547182715271427180715071407121707310 0 7 (87293187909477) box27658_14_gram139 box27658_14_gram140
private theorem box27658_14_gram138_checked : box27658_14_gram138.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram137_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram138_run box27658_14_gram138_left_eq box27658_14_gram138_right_eq box27658_14_gram139_checked box27658_14_gram140_checked

private def box27658_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram137_right.bind (run row27658Orientation.signs 32 0xb174b482b182813282b1b281847182714271b72121303210b187b296925381328271b721b621b7409540213053103210b296b184925381328471827152714051b6215021213053103210b296b284b1848273925381326132b2818471527142718270b170954021303210b0848073b64354714371507140715021327021707310))).map Grid.toRows)
private def box27658_14_gram141_run0 : Option (Grid 12) := box27658_14_gram141_run0Rows.map Grid.ofRows
private theorem box27658_14_gram141_run0_eq : (box27658_14_gram137_right.bind (run row27658Orientation.signs 32 0xb174b482b182813282b1b281847182714271b72121303210b187b296925381328271b721b621b7409540213053103210b296b184925381328471827152714051b6215021213053103210b296b284b1848273925381326132b2818471527142718270b170954021303210b0848073b64354714371507140715021327021707310)) = box27658_14_gram141_run0 := by decide +kernel

private def box27658_14_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram141_run0.bind (run row27658Orientation.signs 32 0xb174b482b182813282b1b281847182714271b72121303210b187b296925381328271b721b621b7409540213053103210b296b184925381328471827152714051))).map Grid.toRows)
private def box27658_14_gram141_run32 : Option (Grid 12) := box27658_14_gram141_run32Rows.map Grid.ofRows
private theorem box27658_14_gram141_run32_eq : (box27658_14_gram141_run0.bind (run row27658Orientation.signs 32 0xb174b482b182813282b1b281847182714271b72121303210b187b296925381328271b721b621b7409540213053103210b296b184925381328471827152714051)) = box27658_14_gram141_run32 := by decide +kernel

private theorem box27658_14_gram141_run : box27658_14_gram137_right.bind (run row27658Orientation.signs 64 0xb174b482b182813282b1b281847182714271b72121303210b187b296925381328271b721b621b7409540213053103210b296b184925381328471827152714051b6215021213053103210b296b284b1848273925381326132b2818471527142718270b170954021303210b0848073b64354714371507140715021327021707310) = box27658_14_gram141_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0xb174b482b182813282b1b281847182714271b72121303210b187b296925381328271b721b621b7409540213053103210b296b184925381328471827152714051b6215021213053103210b296b284b1848273925381326132b2818471527142718270b170954021303210b0848073b64354714371507140715021327021707310 box27658_14_gram141_run0_eq (box27658_14_gram141_run32_eq)

def box27658_14_gram141 : Tree 12 := .close 64 0xb174b482b182813282b1b281847182714271b72121303210b187b296925381328271b721b621b7409540213053103210b296b184925381328471827152714051b6215021213053103210b296b284b1848273925381326132b2818471527142718270b170954021303210b0848073b64354714371507140715021327021707310
private theorem box27658_14_gram141_checked : box27658_14_gram141.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram137_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram141_run (by decide +kernel)

def box27658_14_gram137 : Tree 12 := .split 1 0x3270 1 7 (-77171380648654) box27658_14_gram138 box27658_14_gram141
private theorem box27658_14_gram137_checked : box27658_14_gram137.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram135_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram137_run box27658_14_gram137_left_eq box27658_14_gram137_right_eq box27658_14_gram138_checked box27658_14_gram141_checked

def box27658_14_gram135 : Tree 12 := .split 16 0x32105071213032105074b283b083807386725471827140714251327021707310 0 7 (81973658304862) box27658_14_gram136 box27658_14_gram137
theorem box27658_14_gram135_checked : box27658_14_gram135.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram121_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram135_run box27658_14_gram135_left_eq box27658_14_gram135_right_eq box27658_14_gram136_checked box27658_14_gram137_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
