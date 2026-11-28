module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram2563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2547_right.bind (run row27686Orientation.signs 20 0x6450507360527032537150314031321043a764a5a67552732173507375a1a4715471a37153714371))).map Grid.toRows)
private def box27686_30_gram2563_run0 : Option (Grid 12) := box27686_30_gram2563_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2563_run0_eq : (box27686_30_gram2547_right.bind (run row27686Orientation.signs 20 0x6450507360527032537150314031321043a764a5a67552732173507375a1a4715471a37153714371)) = box27686_30_gram2563_run0 := by decide +kernel

private theorem box27686_30_gram2563_run : box27686_30_gram2547_right.bind (run row27686Orientation.signs 20 0x6450507360527032537150314031321043a764a5a67552732173507375a1a4715471a37153714371) = box27686_30_gram2563_run0 :=
  box27686_30_gram2563_run0_eq

private def box27686_30_gram2563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2563_run0 0 0 3 7 (39405954205447) false).map Grid.toRows)
private def box27686_30_gram2563_left : Option (Grid 12) := box27686_30_gram2563_leftRows.map Grid.ofRows
private theorem box27686_30_gram2563_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2563_run0 0 0 3 7 (39405954205447) false = box27686_30_gram2563_left := by decide +kernel

private def box27686_30_gram2563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2563_run0 0 0 3 7 (39405954205447) true).map Grid.toRows)
private def box27686_30_gram2563_right : Option (Grid 12) := box27686_30_gram2563_rightRows.map Grid.ofRows
private theorem box27686_30_gram2563_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2563_run0 0 0 3 7 (39405954205447) true = box27686_30_gram2563_right := by decide +kernel

private def box27686_30_gram2564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2563_left.bind (run row27686Orientation.signs 30 0xb193a27382732130321061a5b794b384957481732173973142315031a6212130321084a761a59143703287a12130321043a787a3a2732173a3715371))).map Grid.toRows)
private def box27686_30_gram2564_run0 : Option (Grid 12) := box27686_30_gram2564_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2564_run0_eq : (box27686_30_gram2563_left.bind (run row27686Orientation.signs 30 0xb193a27382732130321061a5b794b384957481732173973142315031a6212130321084a761a59143703287a12130321043a787a3a2732173a3715371)) = box27686_30_gram2564_run0 := by decide +kernel

private theorem box27686_30_gram2564_run : box27686_30_gram2563_left.bind (run row27686Orientation.signs 30 0xb193a27382732130321061a5b794b384957481732173973142315031a6212130321084a761a59143703287a12130321043a787a3a2732173a3715371) = box27686_30_gram2564_run0 :=
  box27686_30_gram2564_run0_eq

private def box27686_30_gram2564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2564_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2564_left : Option (Grid 12) := box27686_30_gram2564_leftRows.map Grid.ofRows
private theorem box27686_30_gram2564_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2564_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2564_left := by decide +kernel

private def box27686_30_gram2564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2564_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2564_right : Option (Grid 12) := box27686_30_gram2564_rightRows.map Grid.ofRows
private theorem box27686_30_gram2564_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2564_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2564_right := by decide +kernel

private def box27686_30_gram2565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2564_left.bind (run row27686Orientation.signs 15 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a575a154a182a1a621))).map Grid.toRows)
private def box27686_30_gram2565_run0 : Option (Grid 12) := box27686_30_gram2565_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2565_run0_eq : (box27686_30_gram2564_left.bind (run row27686Orientation.signs 15 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a575a154a182a1a621)) = box27686_30_gram2565_run0 := by decide +kernel

private theorem box27686_30_gram2565_run : box27686_30_gram2564_left.bind (run row27686Orientation.signs 15 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a575a154a182a1a621) = box27686_30_gram2565_run0 :=
  box27686_30_gram2565_run0_eq

private def box27686_30_gram2565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2565_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2565_left : Option (Grid 12) := box27686_30_gram2565_leftRows.map Grid.ofRows
private theorem box27686_30_gram2565_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2565_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram2565_left := by decide +kernel

private def box27686_30_gram2565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2565_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2565_right : Option (Grid 12) := box27686_30_gram2565_rightRows.map Grid.ofRows
private theorem box27686_30_gram2565_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2565_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram2565_right := by decide +kernel

private def box27686_30_gram2566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2565_left.bind (run row27686Orientation.signs 29 0xb753b562b281b271b7617621b1766175b794b1938273527381732173b7815371973176213210b38487a3b193817321739143b16275a1a3714371))).map Grid.toRows)
private def box27686_30_gram2566_run0 : Option (Grid 12) := box27686_30_gram2566_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2566_run0_eq : (box27686_30_gram2565_left.bind (run row27686Orientation.signs 29 0xb753b562b281b271b7617621b1766175b794b1938273527381732173b7815371973176213210b38487a3b193817321739143b16275a1a3714371)) = box27686_30_gram2566_run0 := by decide +kernel

private theorem box27686_30_gram2566_run : box27686_30_gram2565_left.bind (run row27686Orientation.signs 29 0xb753b562b281b271b7617621b1766175b794b1938273527381732173b7815371973176213210b38487a3b193817321739143b16275a1a3714371) = box27686_30_gram2566_run0 :=
  box27686_30_gram2566_run0_eq

def box27686_30_gram2566 : Tree 12 := .close 29 0xb753b562b281b271b7617621b1766175b794b1938273527381732173b7815371973176213210b38487a3b193817321739143b16275a1a3714371
private theorem box27686_30_gram2566_checked : box27686_30_gram2566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2565_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2566_run (by decide +kernel)

private def box27686_30_gram2567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2565_right.bind (run row27686Orientation.signs 22 0x53625371321063b9b37696756375b794b3849574527321739753954375a184a1b781a4715471537143717621))).map Grid.toRows)
private def box27686_30_gram2567_run0 : Option (Grid 12) := box27686_30_gram2567_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2567_run0_eq : (box27686_30_gram2565_right.bind (run row27686Orientation.signs 22 0x53625371321063b9b37696756375b794b3849574527321739753954375a184a1b781a4715471537143717621)) = box27686_30_gram2567_run0 := by decide +kernel

private theorem box27686_30_gram2567_run : box27686_30_gram2565_right.bind (run row27686Orientation.signs 22 0x53625371321063b9b37696756375b794b3849574527321739753954375a184a1b781a4715471537143717621) = box27686_30_gram2567_run0 :=
  box27686_30_gram2567_run0_eq

def box27686_30_gram2567 : Tree 12 := .close 22 0x53625371321063b9b37696756375b794b3849574527321739753954375a184a1b781a4715471537143717621
private theorem box27686_30_gram2567_checked : box27686_30_gram2567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2565_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2567_run (by decide +kernel)

def box27686_30_gram2565 : Tree 12 := .split 15 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a575a154a182a1a621 1 7 (-35352679045231) box27686_30_gram2566 box27686_30_gram2567
private theorem box27686_30_gram2565_checked : box27686_30_gram2565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2564_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2565_run box27686_30_gram2565_left_eq box27686_30_gram2565_right_eq box27686_30_gram2566_checked box27686_30_gram2567_checked

private def box27686_30_gram2568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2564_right.bind (run row27686Orientation.signs 32 0xb265b593b283b562b281b341b490b176b1756175b265b065b79475a390a3b493b193b083b573975391436052b7815371a0314031762143a761a5b384b184a974957475a352738173a073807350739753954384a287a175a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_30_gram2568_run0 : Option (Grid 12) := box27686_30_gram2568_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2568_run0_eq : (box27686_30_gram2564_right.bind (run row27686Orientation.signs 32 0xb265b593b283b562b281b341b490b176b1756175b265b065b79475a390a3b493b193b083b573975391436052b7815371a0314031762143a761a5b384b184a974957475a352738173a073807350739753954384a287a175a154a182a1a471a371a621)) = box27686_30_gram2568_run0 := by decide +kernel

private def box27686_30_gram2568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2568_run0.bind (run row27686Orientation.signs 17 0xb265b593b283b562b281b341b490b176b1756175b265b065b79475a390a3b493b193))).map Grid.toRows)
private def box27686_30_gram2568_run32 : Option (Grid 12) := box27686_30_gram2568_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2568_run32_eq : (box27686_30_gram2568_run0.bind (run row27686Orientation.signs 17 0xb265b593b283b562b281b341b490b176b1756175b265b065b79475a390a3b493b193)) = box27686_30_gram2568_run32 := by decide +kernel

private theorem box27686_30_gram2568_run : box27686_30_gram2564_right.bind (run row27686Orientation.signs 49 0xb265b593b283b562b281b341b490b176b1756175b265b065b79475a390a3b493b193b083b573975391436052b7815371a0314031762143a761a5b384b184a974957475a352738173a073807350739753954384a287a175a154a182a1a471a371a621) = box27686_30_gram2568_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb265b593b283b562b281b341b490b176b1756175b265b065b79475a390a3b493b193b083b573975391436052b7815371a0314031762143a761a5b384b184a974957475a352738173a073807350739753954384a287a175a154a182a1a471a371a621 box27686_30_gram2568_run0_eq (box27686_30_gram2568_run32_eq)

def box27686_30_gram2568 : Tree 12 := .close 49 0xb265b593b283b562b281b341b490b176b1756175b265b065b79475a390a3b493b193b083b573975391436052b7815371a0314031762143a761a5b384b184a974957475a352738173a073807350739753954384a287a175a154a182a1a471a371a621
private theorem box27686_30_gram2568_checked : box27686_30_gram2568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2564_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2568_run (by decide +kernel)

def box27686_30_gram2564 : Tree 12 := .split 30 0xb193a27382732130321061a5b794b384957481732173973142315031a6212130321084a761a59143703287a12130321043a787a3a2732173a3715371 1 10 (136536296550634) box27686_30_gram2565 box27686_30_gram2568
private theorem box27686_30_gram2564_checked : box27686_30_gram2564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2563_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2564_run box27686_30_gram2564_left_eq box27686_30_gram2564_right_eq box27686_30_gram2565_checked box27686_30_gram2568_checked

private def box27686_30_gram2569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2563_right.bind (run row27686Orientation.signs 19 0x21303210a273827321734231213032102173213032102130321043a787a321739143a0727031))).map Grid.toRows)
private def box27686_30_gram2569_run0 : Option (Grid 12) := box27686_30_gram2569_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2569_run0_eq : (box27686_30_gram2563_right.bind (run row27686Orientation.signs 19 0x21303210a273827321734231213032102173213032102130321043a787a321739143a0727031)) = box27686_30_gram2569_run0 := by decide +kernel

private theorem box27686_30_gram2569_run : box27686_30_gram2563_right.bind (run row27686Orientation.signs 19 0x21303210a273827321734231213032102173213032102130321043a787a321739143a0727031) = box27686_30_gram2569_run0 :=
  box27686_30_gram2569_run0_eq

private def box27686_30_gram2569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2569_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2569_left : Option (Grid 12) := box27686_30_gram2569_leftRows.map Grid.ofRows
private theorem box27686_30_gram2569_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2569_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2569_left := by decide +kernel

private def box27686_30_gram2569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2569_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2569_right : Option (Grid 12) := box27686_30_gram2569_rightRows.map Grid.ofRows
private theorem box27686_30_gram2569_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2569_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2569_right := by decide +kernel

private def box27686_30_gram2570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2569_left.bind (run row27686Orientation.signs 17 0x61a5a6216175762161a5a621b38484a761a587a1a62161a5817387a175a154a1a471))).map Grid.toRows)
private def box27686_30_gram2570_run0 : Option (Grid 12) := box27686_30_gram2570_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2570_run0_eq : (box27686_30_gram2569_left.bind (run row27686Orientation.signs 17 0x61a5a6216175762161a5a621b38484a761a587a1a62161a5817387a175a154a1a471)) = box27686_30_gram2570_run0 := by decide +kernel

private theorem box27686_30_gram2570_run : box27686_30_gram2569_left.bind (run row27686Orientation.signs 17 0x61a5a6216175762161a5a621b38484a761a587a1a62161a5817387a175a154a1a471) = box27686_30_gram2570_run0 :=
  box27686_30_gram2570_run0_eq

private def box27686_30_gram2570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2570_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2570_left : Option (Grid 12) := box27686_30_gram2570_leftRows.map Grid.ofRows
private theorem box27686_30_gram2570_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2570_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram2570_left := by decide +kernel

private def box27686_30_gram2570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2570_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2570_right : Option (Grid 12) := box27686_30_gram2570_rightRows.map Grid.ofRows
private theorem box27686_30_gram2570_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2570_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram2570_right := by decide +kernel

private def box27686_30_gram2571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2570_left.bind (run row27686Orientation.signs 32 0xb06560b4b064b493b083b57380736072b56276b187a1b791b781b2816471b371b296b17664756175b79492a382a3b193a27382735273817321735073b162b7819671973150314031762132106175b384a97487a3b1932173914375a15471a37153714371973170317621))).map Grid.toRows)
private def box27686_30_gram2571_run0 : Option (Grid 12) := box27686_30_gram2571_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2571_run0_eq : (box27686_30_gram2570_left.bind (run row27686Orientation.signs 32 0xb06560b4b064b493b083b57380736072b56276b187a1b791b781b2816471b371b296b17664756175b79492a382a3b193a27382735273817321735073b162b7819671973150314031762132106175b384a97487a3b1932173914375a15471a37153714371973170317621)) = box27686_30_gram2571_run0 := by decide +kernel

private def box27686_30_gram2571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2571_run0.bind (run row27686Orientation.signs 21 0xb06560b4b064b493b083b57380736072b56276b187a1b791b781b2816471b371b296b17664756175b794))).map Grid.toRows)
private def box27686_30_gram2571_run32 : Option (Grid 12) := box27686_30_gram2571_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2571_run32_eq : (box27686_30_gram2571_run0.bind (run row27686Orientation.signs 21 0xb06560b4b064b493b083b57380736072b56276b187a1b791b781b2816471b371b296b17664756175b794)) = box27686_30_gram2571_run32 := by decide +kernel

private theorem box27686_30_gram2571_run : box27686_30_gram2570_left.bind (run row27686Orientation.signs 53 0xb06560b4b064b493b083b57380736072b56276b187a1b791b781b2816471b371b296b17664756175b79492a382a3b193a27382735273817321735073b162b7819671973150314031762132106175b384a97487a3b1932173914375a15471a37153714371973170317621) = box27686_30_gram2571_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb06560b4b064b493b083b57380736072b56276b187a1b791b781b2816471b371b296b17664756175b79492a382a3b193a27382735273817321735073b162b7819671973150314031762132106175b384a97487a3b1932173914375a15471a37153714371973170317621 box27686_30_gram2571_run0_eq (box27686_30_gram2571_run32_eq)

def box27686_30_gram2571 : Tree 12 := .close 53 0xb06560b4b064b493b083b57380736072b56276b187a1b791b781b2816471b371b296b17664756175b79492a382a3b193a27382735273817321735073b162b7819671973150314031762132106175b384a97487a3b1932173914375a15471a37153714371973170317621
private theorem box27686_30_gram2571_checked : box27686_30_gram2571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2570_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2571_run (by decide +kernel)

private def box27686_30_gram2572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2570_right.bind (run row27686Orientation.signs 29 0xb265b593b283827352739543b571b37153713210b1766175b794b184957487a384a3b19321739743914375a1b781a4715471a371437197317621))).map Grid.toRows)
private def box27686_30_gram2572_run0 : Option (Grid 12) := box27686_30_gram2572_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2572_run0_eq : (box27686_30_gram2570_right.bind (run row27686Orientation.signs 29 0xb265b593b283827352739543b571b37153713210b1766175b794b184957487a384a3b19321739743914375a1b781a4715471a371437197317621)) = box27686_30_gram2572_run0 := by decide +kernel

private theorem box27686_30_gram2572_run : box27686_30_gram2570_right.bind (run row27686Orientation.signs 29 0xb265b593b283827352739543b571b37153713210b1766175b794b184957487a384a3b19321739743914375a1b781a4715471a371437197317621) = box27686_30_gram2572_run0 :=
  box27686_30_gram2572_run0_eq

def box27686_30_gram2572 : Tree 12 := .close 29 0xb265b593b283827352739543b571b37153713210b1766175b794b184957487a384a3b19321739743914375a1b781a4715471a371437197317621
private theorem box27686_30_gram2572_checked : box27686_30_gram2572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2570_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2572_run (by decide +kernel)

def box27686_30_gram2570 : Tree 12 := .split 17 0x61a5a6216175762161a5a621b38484a761a587a1a62161a5817387a175a154a1a471 1 7 (-35352679045231) box27686_30_gram2571 box27686_30_gram2572
private theorem box27686_30_gram2570_checked : box27686_30_gram2570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2569_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2570_run box27686_30_gram2570_left_eq box27686_30_gram2570_right_eq box27686_30_gram2571_checked box27686_30_gram2572_checked

private def box27686_30_gram2573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2569_right.bind (run row27686Orientation.signs 32 0x52b6b593b2838273b34232a0b490b265b06590a3b593b083b573a273527342736052b7814231503132a0a940b794b384957480a3b193817397539543914387a153715341a0314031954084a743a7b384957487a35273817384a287a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2573_run0 : Option (Grid 12) := box27686_30_gram2573_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2573_run0_eq : (box27686_30_gram2569_right.bind (run row27686Orientation.signs 32 0x52b6b593b2838273b34232a0b490b265b06590a3b593b083b573a273527342736052b7814231503132a0a940b794b384957480a3b193817397539543914387a153715341a0314031954084a743a7b384957487a35273817384a287a175a154a182a1a471a371)) = box27686_30_gram2573_run0 := by decide +kernel

private def box27686_30_gram2573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2573_run0.bind (run row27686Orientation.signs 19 0x52b6b593b2838273b34232a0b490b265b06590a3b593b083b573a273527342736052b7814231))).map Grid.toRows)
private def box27686_30_gram2573_run32 : Option (Grid 12) := box27686_30_gram2573_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2573_run32_eq : (box27686_30_gram2573_run0.bind (run row27686Orientation.signs 19 0x52b6b593b2838273b34232a0b490b265b06590a3b593b083b573a273527342736052b7814231)) = box27686_30_gram2573_run32 := by decide +kernel

private theorem box27686_30_gram2573_run : box27686_30_gram2569_right.bind (run row27686Orientation.signs 51 0x52b6b593b2838273b34232a0b490b265b06590a3b593b083b573a273527342736052b7814231503132a0a940b794b384957480a3b193817397539543914387a153715341a0314031954084a743a7b384957487a35273817384a287a175a154a182a1a471a371) = box27686_30_gram2573_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x52b6b593b2838273b34232a0b490b265b06590a3b593b083b573a273527342736052b7814231503132a0a940b794b384957480a3b193817397539543914387a153715341a0314031954084a743a7b384957487a35273817384a287a175a154a182a1a471a371 box27686_30_gram2573_run0_eq (box27686_30_gram2573_run32_eq)

def box27686_30_gram2573 : Tree 12 := .close 51 0x52b6b593b2838273b34232a0b490b265b06590a3b593b083b573a273527342736052b7814231503132a0a940b794b384957480a3b193817397539543914387a153715341a0314031954084a743a7b384957487a35273817384a287a175a154a182a1a471a371
private theorem box27686_30_gram2573_checked : box27686_30_gram2573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2569_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2573_run (by decide +kernel)

def box27686_30_gram2569 : Tree 12 := .split 19 0x21303210a273827321734231213032102173213032102130321043a787a321739143a0727031 1 10 (136536296550634) box27686_30_gram2570 box27686_30_gram2573
private theorem box27686_30_gram2569_checked : box27686_30_gram2569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2563_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2569_run box27686_30_gram2569_left_eq box27686_30_gram2569_right_eq box27686_30_gram2570_checked box27686_30_gram2573_checked

def box27686_30_gram2563 : Tree 12 := .split 20 0x6450507360527032537150314031321043a764a5a67552732173507375a1a4715471a37153714371 3 7 (39405954205447) box27686_30_gram2564 box27686_30_gram2569
theorem box27686_30_gram2563_checked : box27686_30_gram2563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2547_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2563_run box27686_30_gram2563_left_eq box27686_30_gram2563_right_eq box27686_30_gram2564_checked box27686_30_gram2569_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
