module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

/-! # Gram checks for row 18909 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram102_right.bind (run row18909Orientation.signs 1 0x4251))).map Grid.toRows)
private def box18909_13_gram128_run0 : Option (Grid 12) := box18909_13_gram128_run0Rows.map Grid.ofRows
private theorem box18909_13_gram128_run0_eq : (box18909_13_gram102_right.bind (run row18909Orientation.signs 1 0x4251)) = box18909_13_gram128_run0 := by decide +kernel

private theorem box18909_13_gram128_run : box18909_13_gram102_right.bind (run row18909Orientation.signs 1 0x4251) = box18909_13_gram128_run0 :=
  box18909_13_gram128_run0_eq

private def box18909_13_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram128_run0 0 0 1 9 (56644980149177) false).map Grid.toRows)
private def box18909_13_gram128_left : Option (Grid 12) := box18909_13_gram128_leftRows.map Grid.ofRows
private theorem box18909_13_gram128_left_eq : splitChild? row18909Orientation.signs box18909_13_gram128_run0 0 0 1 9 (56644980149177) false = box18909_13_gram128_left := by decide +kernel

private def box18909_13_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram128_run0 0 0 1 9 (56644980149177) true).map Grid.toRows)
private def box18909_13_gram128_right : Option (Grid 12) := box18909_13_gram128_rightRows.map Grid.ofRows
private theorem box18909_13_gram128_right_eq : splitChild? row18909Orientation.signs box18909_13_gram128_run0 0 0 1 9 (56644980149177) true = box18909_13_gram128_right := by decide +kernel

private def box18909_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram128_left.bind (run row18909Orientation.signs 16 0x7293619376536392639043803210609292519051923121303210619421535391))).map Grid.toRows)
private def box18909_13_gram129_run0 : Option (Grid 12) := box18909_13_gram129_run0Rows.map Grid.ofRows
private theorem box18909_13_gram129_run0_eq : (box18909_13_gram128_left.bind (run row18909Orientation.signs 16 0x7293619376536392639043803210609292519051923121303210619421535391)) = box18909_13_gram129_run0 := by decide +kernel

private theorem box18909_13_gram129_run : box18909_13_gram128_left.bind (run row18909Orientation.signs 16 0x7293619376536392639043803210609292519051923121303210619421535391) = box18909_13_gram129_run0 :=
  box18909_13_gram129_run0_eq

private def box18909_13_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram129_run0 0 0 3 9 (-46198084718756) false).map Grid.toRows)
private def box18909_13_gram129_left : Option (Grid 12) := box18909_13_gram129_leftRows.map Grid.ofRows
private theorem box18909_13_gram129_left_eq : splitChild? row18909Orientation.signs box18909_13_gram129_run0 0 0 3 9 (-46198084718756) false = box18909_13_gram129_left := by decide +kernel

private def box18909_13_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram129_run0 0 0 3 9 (-46198084718756) true).map Grid.toRows)
private def box18909_13_gram129_right : Option (Grid 12) := box18909_13_gram129_rightRows.map Grid.ofRows
private theorem box18909_13_gram129_right_eq : splitChild? row18909Orientation.signs box18909_13_gram129_run0 0 0 3 9 (-46198084718756) true = box18909_13_gram129_right := by decide +kernel

private def box18909_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram129_left.bind (run row18909Orientation.signs 2 0x64937291))).map Grid.toRows)
private def box18909_13_gram130_run0 : Option (Grid 12) := box18909_13_gram130_run0Rows.map Grid.ofRows
private theorem box18909_13_gram130_run0_eq : (box18909_13_gram129_left.bind (run row18909Orientation.signs 2 0x64937291)) = box18909_13_gram130_run0 := by decide +kernel

private theorem box18909_13_gram130_run : box18909_13_gram129_left.bind (run row18909Orientation.signs 2 0x64937291) = box18909_13_gram130_run0 :=
  box18909_13_gram130_run0_eq

private def box18909_13_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram130_run0 0 0 5 9 (52626001453871) false).map Grid.toRows)
private def box18909_13_gram130_left : Option (Grid 12) := box18909_13_gram130_leftRows.map Grid.ofRows
private theorem box18909_13_gram130_left_eq : splitChild? row18909Orientation.signs box18909_13_gram130_run0 0 0 5 9 (52626001453871) false = box18909_13_gram130_left := by decide +kernel

private def box18909_13_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram130_run0 0 0 5 9 (52626001453871) true).map Grid.toRows)
private def box18909_13_gram130_right : Option (Grid 12) := box18909_13_gram130_rightRows.map Grid.ofRows
private theorem box18909_13_gram130_right_eq : splitChild? row18909Orientation.signs box18909_13_gram130_run0 0 0 5 9 (52626001453871) true = box18909_13_gram130_right := by decide +kernel

private def box18909_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram130_left.bind (run row18909Orientation.signs 21 0x213032107293925321532130321021532130321021534231213032104296439521536172769154915391))).map Grid.toRows)
private def box18909_13_gram131_run0 : Option (Grid 12) := box18909_13_gram131_run0Rows.map Grid.ofRows
private theorem box18909_13_gram131_run0_eq : (box18909_13_gram130_left.bind (run row18909Orientation.signs 21 0x213032107293925321532130321021532130321021534231213032104296439521536172769154915391)) = box18909_13_gram131_run0 := by decide +kernel

private theorem box18909_13_gram131_run : box18909_13_gram130_left.bind (run row18909Orientation.signs 21 0x213032107293925321532130321021532130321021534231213032104296439521536172769154915391) = box18909_13_gram131_run0 :=
  box18909_13_gram131_run0_eq

private def box18909_13_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram131_run0 0 0 1 9 (42163636125752) false).map Grid.toRows)
private def box18909_13_gram131_left : Option (Grid 12) := box18909_13_gram131_leftRows.map Grid.ofRows
private theorem box18909_13_gram131_left_eq : splitChild? row18909Orientation.signs box18909_13_gram131_run0 0 0 1 9 (42163636125752) false = box18909_13_gram131_left := by decide +kernel

private def box18909_13_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram131_run0 0 0 1 9 (42163636125752) true).map Grid.toRows)
private def box18909_13_gram131_right : Option (Grid 12) := box18909_13_gram131_rightRows.map Grid.ofRows
private theorem box18909_13_gram131_right_eq : splitChild? row18909Orientation.signs box18909_13_gram131_run0 0 0 1 9 (42163636125752) true = box18909_13_gram131_right := by decide +kernel

private def box18909_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram131_left.bind (run row18909Orientation.signs 10 0x3291925121303210219595329132329192519231))).map Grid.toRows)
private def box18909_13_gram132_run0 : Option (Grid 12) := box18909_13_gram132_run0Rows.map Grid.ofRows
private theorem box18909_13_gram132_run0_eq : (box18909_13_gram131_left.bind (run row18909Orientation.signs 10 0x3291925121303210219595329132329192519231)) = box18909_13_gram132_run0 := by decide +kernel

private theorem box18909_13_gram132_run : box18909_13_gram131_left.bind (run row18909Orientation.signs 10 0x3291925121303210219595329132329192519231) = box18909_13_gram132_run0 :=
  box18909_13_gram132_run0_eq

def box18909_13_gram132 : Tree 12 := .close 10 0x3291925121303210219595329132329192519231
private theorem box18909_13_gram132_checked : box18909_13_gram132.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram131_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram132_run (by decide +kernel)

private def box18909_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram131_right.bind (run row18909Orientation.signs 6 0x219661946472617276917491))).map Grid.toRows)
private def box18909_13_gram133_run0 : Option (Grid 12) := box18909_13_gram133_run0Rows.map Grid.ofRows
private theorem box18909_13_gram133_run0_eq : (box18909_13_gram131_right.bind (run row18909Orientation.signs 6 0x219661946472617276917491)) = box18909_13_gram133_run0 := by decide +kernel

private theorem box18909_13_gram133_run : box18909_13_gram131_right.bind (run row18909Orientation.signs 6 0x219661946472617276917491) = box18909_13_gram133_run0 :=
  box18909_13_gram133_run0_eq

def box18909_13_gram133 : Tree 12 := .close 6 0x219661946472617276917491
private theorem box18909_13_gram133_checked : box18909_13_gram133.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram131_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram133_run (by decide +kernel)

def box18909_13_gram131 : Tree 12 := .split 21 0x213032107293925321532130321021532130321021534231213032104296439521536172769154915391 1 9 (42163636125752) box18909_13_gram132 box18909_13_gram133
private theorem box18909_13_gram131_checked : box18909_13_gram131.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram130_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram131_run box18909_13_gram131_left_eq box18909_13_gram131_right_eq box18909_13_gram132_checked box18909_13_gram133_checked

private def box18909_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram130_right.bind (run row18909Orientation.signs 20 0x21966194647261729132769174917291925192314231213032104296219361727691729192512130))).map Grid.toRows)
private def box18909_13_gram134_run0 : Option (Grid 12) := box18909_13_gram134_run0Rows.map Grid.ofRows
private theorem box18909_13_gram134_run0_eq : (box18909_13_gram130_right.bind (run row18909Orientation.signs 20 0x21966194647261729132769174917291925192314231213032104296219361727691729192512130)) = box18909_13_gram134_run0 := by decide +kernel

private theorem box18909_13_gram134_run : box18909_13_gram130_right.bind (run row18909Orientation.signs 20 0x21966194647261729132769174917291925192314231213032104296219361727691729192512130) = box18909_13_gram134_run0 :=
  box18909_13_gram134_run0_eq

def box18909_13_gram134 : Tree 12 := .close 20 0x21966194647261729132769174917291925192314231213032104296219361727691729192512130
private theorem box18909_13_gram134_checked : box18909_13_gram134.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram130_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram134_run (by decide +kernel)

def box18909_13_gram130 : Tree 12 := .split 2 0x64937291 5 9 (52626001453871) box18909_13_gram131 box18909_13_gram134
private theorem box18909_13_gram130_checked : box18909_13_gram130.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram129_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram130_run box18909_13_gram130_left_eq box18909_13_gram130_right_eq box18909_13_gram131_checked box18909_13_gram134_checked

private def box18909_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram129_right.bind (run row18909Orientation.signs 25 0x6194619264729152769174917291923142312130321042966493729371932193925363926192617276915391729192312130))).map Grid.toRows)
private def box18909_13_gram135_run0 : Option (Grid 12) := box18909_13_gram135_run0Rows.map Grid.ofRows
private theorem box18909_13_gram135_run0_eq : (box18909_13_gram129_right.bind (run row18909Orientation.signs 25 0x6194619264729152769174917291923142312130321042966493729371932193925363926192617276915391729192312130)) = box18909_13_gram135_run0 := by decide +kernel

private theorem box18909_13_gram135_run : box18909_13_gram129_right.bind (run row18909Orientation.signs 25 0x6194619264729152769174917291923142312130321042966493729371932193925363926192617276915391729192312130) = box18909_13_gram135_run0 :=
  box18909_13_gram135_run0_eq

def box18909_13_gram135 : Tree 12 := .close 25 0x6194619264729152769174917291923142312130321042966493729371932193925363926192617276915391729192312130
private theorem box18909_13_gram135_checked : box18909_13_gram135.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram129_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram135_run (by decide +kernel)

def box18909_13_gram129 : Tree 12 := .split 16 0x7293619376536392639043803210609292519051923121303210619421535391 3 9 (-46198084718756) box18909_13_gram130 box18909_13_gram135
private theorem box18909_13_gram129_checked : box18909_13_gram129.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram128_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram129_run box18909_13_gram129_left_eq box18909_13_gram129_right_eq box18909_13_gram130_checked box18909_13_gram135_checked

private def box18909_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram128_right.bind (run row18909Orientation.signs 3 0x439554919051))).map Grid.toRows)
private def box18909_13_gram136_run0 : Option (Grid 12) := box18909_13_gram136_run0Rows.map Grid.ofRows
private theorem box18909_13_gram136_run0_eq : (box18909_13_gram128_right.bind (run row18909Orientation.signs 3 0x439554919051)) = box18909_13_gram136_run0 := by decide +kernel

private theorem box18909_13_gram136_run : box18909_13_gram128_right.bind (run row18909Orientation.signs 3 0x439554919051) = box18909_13_gram136_run0 :=
  box18909_13_gram136_run0_eq

private def box18909_13_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram136_run0 0 0 3 9 (-46198084718756) false).map Grid.toRows)
private def box18909_13_gram136_left : Option (Grid 12) := box18909_13_gram136_leftRows.map Grid.ofRows
private theorem box18909_13_gram136_left_eq : splitChild? row18909Orientation.signs box18909_13_gram136_run0 0 0 3 9 (-46198084718756) false = box18909_13_gram136_left := by decide +kernel

private def box18909_13_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram136_run0 0 0 3 9 (-46198084718756) true).map Grid.toRows)
private def box18909_13_gram136_right : Option (Grid 12) := box18909_13_gram136_rightRows.map Grid.ofRows
private theorem box18909_13_gram136_right_eq : splitChild? row18909Orientation.signs box18909_13_gram136_run0 0 0 3 9 (-46198084718756) true = box18909_13_gram136_right := by decide +kernel

private def box18909_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram136_left.bind (run row18909Orientation.signs 2 0x43919031))).map Grid.toRows)
private def box18909_13_gram137_run0 : Option (Grid 12) := box18909_13_gram137_run0Rows.map Grid.ofRows
private theorem box18909_13_gram137_run0_eq : (box18909_13_gram136_left.bind (run row18909Orientation.signs 2 0x43919031)) = box18909_13_gram137_run0 := by decide +kernel

private theorem box18909_13_gram137_run : box18909_13_gram136_left.bind (run row18909Orientation.signs 2 0x43919031) = box18909_13_gram137_run0 :=
  box18909_13_gram137_run0_eq

private def box18909_13_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram137_run0 0 0 5 9 (52626001453871) false).map Grid.toRows)
private def box18909_13_gram137_left : Option (Grid 12) := box18909_13_gram137_leftRows.map Grid.ofRows
private theorem box18909_13_gram137_left_eq : splitChild? row18909Orientation.signs box18909_13_gram137_run0 0 0 5 9 (52626001453871) false = box18909_13_gram137_left := by decide +kernel

private def box18909_13_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram137_run0 0 0 5 9 (52626001453871) true).map Grid.toRows)
private def box18909_13_gram137_right : Option (Grid 12) := box18909_13_gram137_rightRows.map Grid.ofRows
private theorem box18909_13_gram137_right_eq : splitChild? row18909Orientation.signs box18909_13_gram137_run0 0 0 5 9 (52626001453871) true = box18909_13_gram137_right := by decide +kernel

private def box18909_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram137_left.bind (run row18909Orientation.signs 26 0x61946593649321536392213032109253215321303210213032102153321021536390213032102153609221303210925321535391))).map Grid.toRows)
private def box18909_13_gram138_run0 : Option (Grid 12) := box18909_13_gram138_run0Rows.map Grid.ofRows
private theorem box18909_13_gram138_run0_eq : (box18909_13_gram137_left.bind (run row18909Orientation.signs 26 0x61946593649321536392213032109253215321303210213032102153321021536390213032102153609221303210925321535391)) = box18909_13_gram138_run0 := by decide +kernel

private theorem box18909_13_gram138_run : box18909_13_gram137_left.bind (run row18909Orientation.signs 26 0x61946593649321536392213032109253215321303210213032102153321021536390213032102153609221303210925321535391) = box18909_13_gram138_run0 :=
  box18909_13_gram138_run0_eq

private def box18909_13_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram138_run0 0 0 1 9 (71126324172602) false).map Grid.toRows)
private def box18909_13_gram138_left : Option (Grid 12) := box18909_13_gram138_leftRows.map Grid.ofRows
private theorem box18909_13_gram138_left_eq : splitChild? row18909Orientation.signs box18909_13_gram138_run0 0 0 1 9 (71126324172602) false = box18909_13_gram138_left := by decide +kernel

private def box18909_13_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram138_run0 0 0 1 9 (71126324172602) true).map Grid.toRows)
private def box18909_13_gram138_right : Option (Grid 12) := box18909_13_gram138_rightRows.map Grid.ofRows
private theorem box18909_13_gram138_right_eq : splitChild? row18909Orientation.signs box18909_13_gram138_run0 0 0 1 9 (71126324172602) true = box18909_13_gram138_right := by decide +kernel

private def box18909_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram138_left.bind (run row18909Orientation.signs 14 0x31202196619565946194645392536152653254916391539143913210))).map Grid.toRows)
private def box18909_13_gram139_run0 : Option (Grid 12) := box18909_13_gram139_run0Rows.map Grid.ofRows
private theorem box18909_13_gram139_run0_eq : (box18909_13_gram138_left.bind (run row18909Orientation.signs 14 0x31202196619565946194645392536152653254916391539143913210)) = box18909_13_gram139_run0 := by decide +kernel

private theorem box18909_13_gram139_run : box18909_13_gram138_left.bind (run row18909Orientation.signs 14 0x31202196619565946194645392536152653254916391539143913210) = box18909_13_gram139_run0 :=
  box18909_13_gram139_run0_eq

def box18909_13_gram139 : Tree 12 := .close 14 0x31202196619565946194645392536152653254916391539143913210
private theorem box18909_13_gram139_checked : box18909_13_gram139.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram138_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram139_run (by decide +kernel)

private def box18909_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram138_right.bind (run row18909Orientation.signs 10 0x2196619561946453925361526532549163915391))).map Grid.toRows)
private def box18909_13_gram140_run0 : Option (Grid 12) := box18909_13_gram140_run0Rows.map Grid.ofRows
private theorem box18909_13_gram140_run0_eq : (box18909_13_gram138_right.bind (run row18909Orientation.signs 10 0x2196619561946453925361526532549163915391)) = box18909_13_gram140_run0 := by decide +kernel

private theorem box18909_13_gram140_run : box18909_13_gram138_right.bind (run row18909Orientation.signs 10 0x2196619561946453925361526532549163915391) = box18909_13_gram140_run0 :=
  box18909_13_gram140_run0_eq

def box18909_13_gram140 : Tree 12 := .close 10 0x2196619561946453925361526532549163915391
private theorem box18909_13_gram140_checked : box18909_13_gram140.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram138_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram140_run (by decide +kernel)

def box18909_13_gram138 : Tree 12 := .split 26 0x61946593649321536392213032109253215321303210213032102153321021536390213032102153609221303210925321535391 1 9 (71126324172602) box18909_13_gram139 box18909_13_gram140
private theorem box18909_13_gram138_checked : box18909_13_gram138.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram137_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram138_run box18909_13_gram138_left_eq box18909_13_gram138_right_eq box18909_13_gram139_checked box18909_13_gram140_checked

private def box18909_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram137_right.bind (run row18909Orientation.signs 4 0x6390609292539051))).map Grid.toRows)
private def box18909_13_gram141_run0 : Option (Grid 12) := box18909_13_gram141_run0Rows.map Grid.ofRows
private theorem box18909_13_gram141_run0_eq : (box18909_13_gram137_right.bind (run row18909Orientation.signs 4 0x6390609292539051)) = box18909_13_gram141_run0 := by decide +kernel

private theorem box18909_13_gram141_run : box18909_13_gram137_right.bind (run row18909Orientation.signs 4 0x6390609292539051) = box18909_13_gram141_run0 :=
  box18909_13_gram141_run0_eq

private def box18909_13_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram141_run0 0 0 1 9 (71126324172602) false).map Grid.toRows)
private def box18909_13_gram141_left : Option (Grid 12) := box18909_13_gram141_leftRows.map Grid.ofRows
private theorem box18909_13_gram141_left_eq : splitChild? row18909Orientation.signs box18909_13_gram141_run0 0 0 1 9 (71126324172602) false = box18909_13_gram141_left := by decide +kernel

private def box18909_13_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram141_run0 0 0 1 9 (71126324172602) true).map Grid.toRows)
private def box18909_13_gram141_right : Option (Grid 12) := box18909_13_gram141_rightRows.map Grid.ofRows
private theorem box18909_13_gram141_right_eq : splitChild? row18909Orientation.signs box18909_13_gram141_run0 0 0 1 9 (71126324172602) true = box18909_13_gram141_right := by decide +kernel

private def box18909_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram141_left.bind (run row18909Orientation.signs 19 0x2196619561946453925363926152653263919251213032106194659364939253215353914391))).map Grid.toRows)
private def box18909_13_gram142_run0 : Option (Grid 12) := box18909_13_gram142_run0Rows.map Grid.ofRows
private theorem box18909_13_gram142_run0_eq : (box18909_13_gram141_left.bind (run row18909Orientation.signs 19 0x2196619561946453925363926152653263919251213032106194659364939253215353914391)) = box18909_13_gram142_run0 := by decide +kernel

private theorem box18909_13_gram142_run : box18909_13_gram141_left.bind (run row18909Orientation.signs 19 0x2196619561946453925363926152653263919251213032106194659364939253215353914391) = box18909_13_gram142_run0 :=
  box18909_13_gram142_run0_eq

def box18909_13_gram142 : Tree 12 := .close 19 0x2196619561946453925363926152653263919251213032106194659364939253215353914391
private theorem box18909_13_gram142_checked : box18909_13_gram142.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram141_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram142_run (by decide +kernel)

private def box18909_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram141_right.bind (run row18909Orientation.signs 19 0x3120219661956594619464536392615265326391329061946593649392535491539143919051))).map Grid.toRows)
private def box18909_13_gram143_run0 : Option (Grid 12) := box18909_13_gram143_run0Rows.map Grid.ofRows
private theorem box18909_13_gram143_run0_eq : (box18909_13_gram141_right.bind (run row18909Orientation.signs 19 0x3120219661956594619464536392615265326391329061946593649392535491539143919051)) = box18909_13_gram143_run0 := by decide +kernel

private theorem box18909_13_gram143_run : box18909_13_gram141_right.bind (run row18909Orientation.signs 19 0x3120219661956594619464536392615265326391329061946593649392535491539143919051) = box18909_13_gram143_run0 :=
  box18909_13_gram143_run0_eq

def box18909_13_gram143 : Tree 12 := .close 19 0x3120219661956594619464536392615265326391329061946593649392535491539143919051
private theorem box18909_13_gram143_checked : box18909_13_gram143.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram141_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram143_run (by decide +kernel)

def box18909_13_gram141 : Tree 12 := .split 4 0x6390609292539051 1 9 (71126324172602) box18909_13_gram142 box18909_13_gram143
private theorem box18909_13_gram141_checked : box18909_13_gram141.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram137_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram141_run box18909_13_gram141_left_eq box18909_13_gram141_right_eq box18909_13_gram142_checked box18909_13_gram143_checked

def box18909_13_gram137 : Tree 12 := .split 2 0x43919031 5 9 (52626001453871) box18909_13_gram138 box18909_13_gram141
private theorem box18909_13_gram137_checked : box18909_13_gram137.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram136_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram137_run box18909_13_gram137_left_eq box18909_13_gram137_right_eq box18909_13_gram138_checked box18909_13_gram141_checked

private def box18909_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram136_right.bind (run row18909Orientation.signs 14 0x92532153213032102153213032104391213032104395215353919031))).map Grid.toRows)
private def box18909_13_gram144_run0 : Option (Grid 12) := box18909_13_gram144_run0Rows.map Grid.ofRows
private theorem box18909_13_gram144_run0_eq : (box18909_13_gram136_right.bind (run row18909Orientation.signs 14 0x92532153213032102153213032104391213032104395215353919031)) = box18909_13_gram144_run0 := by decide +kernel

private theorem box18909_13_gram144_run : box18909_13_gram136_right.bind (run row18909Orientation.signs 14 0x92532153213032102153213032104391213032104395215353919031) = box18909_13_gram144_run0 :=
  box18909_13_gram144_run0_eq

private def box18909_13_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram144_run0 0 0 5 9 (52626001453871) false).map Grid.toRows)
private def box18909_13_gram144_left : Option (Grid 12) := box18909_13_gram144_leftRows.map Grid.ofRows
private theorem box18909_13_gram144_left_eq : splitChild? row18909Orientation.signs box18909_13_gram144_run0 0 0 5 9 (52626001453871) false = box18909_13_gram144_left := by decide +kernel

private def box18909_13_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram144_run0 0 0 5 9 (52626001453871) true).map Grid.toRows)
private def box18909_13_gram144_right : Option (Grid 12) := box18909_13_gram144_rightRows.map Grid.ofRows
private theorem box18909_13_gram144_right_eq : splitChild? row18909Orientation.signs box18909_13_gram144_run0 0 0 5 9 (52626001453871) true = box18909_13_gram144_right := by decide +kernel

private def box18909_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram144_left.bind (run row18909Orientation.signs 8 0x61946593649361936392639092536092))).map Grid.toRows)
private def box18909_13_gram145_run0 : Option (Grid 12) := box18909_13_gram145_run0Rows.map Grid.ofRows
private theorem box18909_13_gram145_run0_eq : (box18909_13_gram144_left.bind (run row18909Orientation.signs 8 0x61946593649361936392639092536092)) = box18909_13_gram145_run0 := by decide +kernel

private theorem box18909_13_gram145_run : box18909_13_gram144_left.bind (run row18909Orientation.signs 8 0x61946593649361936392639092536092) = box18909_13_gram145_run0 :=
  box18909_13_gram145_run0_eq

private def box18909_13_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram145_run0 0 0 1 9 (71126324172602) false).map Grid.toRows)
private def box18909_13_gram145_left : Option (Grid 12) := box18909_13_gram145_leftRows.map Grid.ofRows
private theorem box18909_13_gram145_left_eq : splitChild? row18909Orientation.signs box18909_13_gram145_run0 0 0 1 9 (71126324172602) false = box18909_13_gram145_left := by decide +kernel

private def box18909_13_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram145_run0 0 0 1 9 (71126324172602) true).map Grid.toRows)
private def box18909_13_gram145_right : Option (Grid 12) := box18909_13_gram145_rightRows.map Grid.ofRows
private theorem box18909_13_gram145_right_eq : splitChild? row18909Orientation.signs box18909_13_gram145_run0 0 0 1 9 (71126324172602) true = box18909_13_gram145_right := by decide +kernel

private def box18909_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram145_left.bind (run row18909Orientation.signs 16 0x9261924142312130321042962196619464939253615265326591639153914391))).map Grid.toRows)
private def box18909_13_gram146_run0 : Option (Grid 12) := box18909_13_gram146_run0Rows.map Grid.ofRows
private theorem box18909_13_gram146_run0_eq : (box18909_13_gram145_left.bind (run row18909Orientation.signs 16 0x9261924142312130321042962196619464939253615265326591639153914391)) = box18909_13_gram146_run0 := by decide +kernel

private theorem box18909_13_gram146_run : box18909_13_gram145_left.bind (run row18909Orientation.signs 16 0x9261924142312130321042962196619464939253615265326591639153914391) = box18909_13_gram146_run0 :=
  box18909_13_gram146_run0_eq

def box18909_13_gram146 : Tree 12 := .close 16 0x9261924142312130321042962196619464939253615265326591639153914391
private theorem box18909_13_gram146_checked : box18909_13_gram146.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram145_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram146_run (by decide +kernel)

private def box18909_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram145_right.bind (run row18909Orientation.signs 9 0x312021966195619461526532659163915391))).map Grid.toRows)
private def box18909_13_gram147_run0 : Option (Grid 12) := box18909_13_gram147_run0Rows.map Grid.ofRows
private theorem box18909_13_gram147_run0_eq : (box18909_13_gram145_right.bind (run row18909Orientation.signs 9 0x312021966195619461526532659163915391)) = box18909_13_gram147_run0 := by decide +kernel

private theorem box18909_13_gram147_run : box18909_13_gram145_right.bind (run row18909Orientation.signs 9 0x312021966195619461526532659163915391) = box18909_13_gram147_run0 :=
  box18909_13_gram147_run0_eq

def box18909_13_gram147 : Tree 12 := .close 9 0x312021966195619461526532659163915391
private theorem box18909_13_gram147_checked : box18909_13_gram147.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram145_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram147_run (by decide +kernel)

def box18909_13_gram145 : Tree 12 := .split 8 0x61946593649361936392639092536092 1 9 (71126324172602) box18909_13_gram146 box18909_13_gram147
private theorem box18909_13_gram145_checked : box18909_13_gram145.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram144_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram145_run box18909_13_gram145_left_eq box18909_13_gram145_right_eq box18909_13_gram146_checked box18909_13_gram147_checked

private def box18909_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram144_right.bind (run row18909Orientation.signs 26 0x91545493954354329341534143212130321042962196619464936193925363924231639021303210925321535491539121303210))).map Grid.toRows)
private def box18909_13_gram148_run0 : Option (Grid 12) := box18909_13_gram148_run0Rows.map Grid.ofRows
private theorem box18909_13_gram148_run0_eq : (box18909_13_gram144_right.bind (run row18909Orientation.signs 26 0x91545493954354329341534143212130321042962196619464936193925363924231639021303210925321535491539121303210)) = box18909_13_gram148_run0 := by decide +kernel

private theorem box18909_13_gram148_run : box18909_13_gram144_right.bind (run row18909Orientation.signs 26 0x91545493954354329341534143212130321042962196619464936193925363924231639021303210925321535491539121303210) = box18909_13_gram148_run0 :=
  box18909_13_gram148_run0_eq

def box18909_13_gram148 : Tree 12 := .close 26 0x91545493954354329341534143212130321042962196619464936193925363924231639021303210925321535491539121303210
private theorem box18909_13_gram148_checked : box18909_13_gram148.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram144_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram148_run (by decide +kernel)

def box18909_13_gram144 : Tree 12 := .split 14 0x92532153213032102153213032104391213032104395215353919031 5 9 (52626001453871) box18909_13_gram145 box18909_13_gram148
private theorem box18909_13_gram144_checked : box18909_13_gram144.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram136_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram144_run box18909_13_gram144_left_eq box18909_13_gram144_right_eq box18909_13_gram145_checked box18909_13_gram148_checked

def box18909_13_gram136 : Tree 12 := .split 3 0x439554919051 3 9 (-46198084718756) box18909_13_gram137 box18909_13_gram144
private theorem box18909_13_gram136_checked : box18909_13_gram136.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram128_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram136_run box18909_13_gram136_left_eq box18909_13_gram136_right_eq box18909_13_gram137_checked box18909_13_gram144_checked

def box18909_13_gram128 : Tree 12 := .split 1 0x4251 1 9 (56644980149177) box18909_13_gram129 box18909_13_gram136
theorem box18909_13_gram128_checked : box18909_13_gram128.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram102_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram128_run box18909_13_gram128_left_eq box18909_13_gram128_right_eq box18909_13_gram129_checked box18909_13_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
