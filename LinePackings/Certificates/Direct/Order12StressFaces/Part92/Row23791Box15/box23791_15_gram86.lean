module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box15.Bounds

/-! # Gram checks for row 23791 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram74_right.bind (run row23791Orientation.signs 32 0x54818261806142518132b28182618532813282613210615260528132826173215021213071203210813282612130321061528132213032102130321021303210))).map Grid.toRows)
private def box23791_15_gram86_run0 : Option (Grid 12) := box23791_15_gram86_run0Rows.map Grid.ofRows
private theorem box23791_15_gram86_run0_eq : (box23791_15_gram74_right.bind (run row23791Orientation.signs 32 0x54818261806142518132b28182618532813282613210615260528132826173215021213071203210813282612130321061528132213032102130321021303210)) = box23791_15_gram86_run0 := by decide +kernel

private theorem box23791_15_gram86_run : box23791_15_gram74_right.bind (run row23791Orientation.signs 32 0x54818261806142518132b28182618532813282613210615260528132826173215021213071203210813282612130321061528132213032102130321021303210) = box23791_15_gram86_run0 :=
  box23791_15_gram86_run0_eq

private def box23791_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram86_run0 0 0 0 7 (189228483057672) false).map Grid.toRows)
private def box23791_15_gram86_left : Option (Grid 12) := box23791_15_gram86_leftRows.map Grid.ofRows
private theorem box23791_15_gram86_left_eq : splitChild? row23791Orientation.signs box23791_15_gram86_run0 0 0 0 7 (189228483057672) false = box23791_15_gram86_left := by decide +kernel

private def box23791_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram86_run0 0 0 0 7 (189228483057672) true).map Grid.toRows)
private def box23791_15_gram86_right : Option (Grid 12) := box23791_15_gram86_rightRows.map Grid.ofRows
private theorem box23791_15_gram86_right_eq : splitChild? row23791Orientation.signs box23791_15_gram86_run0 0 0 0 7 (189228483057672) true = box23791_15_gram86_right := by decide +kernel

private def box23791_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram86_left.bind (run row23791Orientation.signs 5 0x42518421732173207120))).map Grid.toRows)
private def box23791_15_gram87_run0 : Option (Grid 12) := box23791_15_gram87_run0Rows.map Grid.ofRows
private theorem box23791_15_gram87_run0_eq : (box23791_15_gram86_left.bind (run row23791Orientation.signs 5 0x42518421732173207120)) = box23791_15_gram87_run0 := by decide +kernel

private theorem box23791_15_gram87_run : box23791_15_gram86_left.bind (run row23791Orientation.signs 5 0x42518421732173207120) = box23791_15_gram87_run0 :=
  box23791_15_gram87_run0_eq

private def box23791_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram87_run0 0 0 0 7 (178993295761789) false).map Grid.toRows)
private def box23791_15_gram87_left : Option (Grid 12) := box23791_15_gram87_leftRows.map Grid.ofRows
private theorem box23791_15_gram87_left_eq : splitChild? row23791Orientation.signs box23791_15_gram87_run0 0 0 0 7 (178993295761789) false = box23791_15_gram87_left := by decide +kernel

private def box23791_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram87_run0 0 0 0 7 (178993295761789) true).map Grid.toRows)
private def box23791_15_gram87_right : Option (Grid 12) := box23791_15_gram87_rightRows.map Grid.ofRows
private theorem box23791_15_gram87_right_eq : splitChild? row23791Orientation.signs box23791_15_gram87_run0 0 0 0 7 (178993295761789) true = box23791_15_gram87_right := by decide +kernel

private def box23791_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram87_left.bind (run row23791Orientation.signs 32 0x84b264814281406184b264814281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b382428184b2b273b382b273b3824281b273b38273217120))).map Grid.toRows)
private def box23791_15_gram88_run0 : Option (Grid 12) := box23791_15_gram88_run0Rows.map Grid.ofRows
private theorem box23791_15_gram88_run0_eq : (box23791_15_gram87_left.bind (run row23791Orientation.signs 32 0x84b264814281406184b264814281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b382428184b2b273b382b273b3824281b273b38273217120)) = box23791_15_gram88_run0 := by decide +kernel

private def box23791_15_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram88_run0.bind (run row23791Orientation.signs 1 0x84b2))).map Grid.toRows)
private def box23791_15_gram88_run32 : Option (Grid 12) := box23791_15_gram88_run32Rows.map Grid.ofRows
private theorem box23791_15_gram88_run32_eq : (box23791_15_gram88_run0.bind (run row23791Orientation.signs 1 0x84b2)) = box23791_15_gram88_run32 := by decide +kernel

private theorem box23791_15_gram88_run : box23791_15_gram87_left.bind (run row23791Orientation.signs 33 0x84b264814281406184b264814281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b382428184b2b273b382b273b3824281b273b38273217120) = box23791_15_gram88_run32 :=
  run_from_eq row23791Orientation.signs 32 1 0x84b264814281406184b264814281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b382428184b2b273b382b273b3824281b273b38273217120 box23791_15_gram88_run0_eq (box23791_15_gram88_run32_eq)

private def box23791_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram88_run32 0 0 1 2 (98583023166304) false).map Grid.toRows)
private def box23791_15_gram88_left : Option (Grid 12) := box23791_15_gram88_leftRows.map Grid.ofRows
private theorem box23791_15_gram88_left_eq : splitChild? row23791Orientation.signs box23791_15_gram88_run32 0 0 1 2 (98583023166304) false = box23791_15_gram88_left := by decide +kernel

private def box23791_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram88_run32 0 0 1 2 (98583023166304) true).map Grid.toRows)
private def box23791_15_gram88_right : Option (Grid 12) := box23791_15_gram88_rightRows.map Grid.ofRows
private theorem box23791_15_gram88_right_eq : splitChild? row23791Orientation.signs box23791_15_gram88_run32 0 0 1 2 (98583023166304) true = box23791_15_gram88_right := by decide +kernel

private def box23791_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram88_left.bind (run row23791Orientation.signs 32 0x94a7948697a4978387b284b264814281746182616490948094a797a497839083b273986387b284b2b3826352615260528132803242818761746182617621732153215021946071203210))).map Grid.toRows)
private def box23791_15_gram89_run0 : Option (Grid 12) := box23791_15_gram89_run0Rows.map Grid.ofRows
private theorem box23791_15_gram89_run0_eq : (box23791_15_gram88_left.bind (run row23791Orientation.signs 32 0x94a7948697a4978387b284b264814281746182616490948094a797a497839083b273986387b284b2b3826352615260528132803242818761746182617621732153215021946071203210)) = box23791_15_gram89_run0 := by decide +kernel

private def box23791_15_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram89_run0.bind (run row23791Orientation.signs 5 0x94a7948697a4978387b2))).map Grid.toRows)
private def box23791_15_gram89_run32 : Option (Grid 12) := box23791_15_gram89_run32Rows.map Grid.ofRows
private theorem box23791_15_gram89_run32_eq : (box23791_15_gram89_run0.bind (run row23791Orientation.signs 5 0x94a7948697a4978387b2)) = box23791_15_gram89_run32 := by decide +kernel

private theorem box23791_15_gram89_run : box23791_15_gram88_left.bind (run row23791Orientation.signs 37 0x94a7948697a4978387b284b264814281746182616490948094a797a497839083b273986387b284b2b3826352615260528132803242818761746182617621732153215021946071203210) = box23791_15_gram89_run32 :=
  run_from_eq row23791Orientation.signs 32 5 0x94a7948697a4978387b284b264814281746182616490948094a797a497839083b273986387b284b2b3826352615260528132803242818761746182617621732153215021946071203210 box23791_15_gram89_run0_eq (box23791_15_gram89_run32_eq)

def box23791_15_gram89 : Tree 12 := .close 37 0x94a7948697a4978387b284b264814281746182616490948094a797a497839083b273986387b284b2b3826352615260528132803242818761746182617621732153215021946071203210
private theorem box23791_15_gram89_checked : box23791_15_gram89.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram88_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram89_run (by decide +kernel)

private def box23791_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram88_right.bind (run row23791Orientation.signs 29 0x764176216490712074a994a7948697a497839083986384b263526152605264814281746182618721762173215321802150219460213071203210))).map Grid.toRows)
private def box23791_15_gram90_run0 : Option (Grid 12) := box23791_15_gram90_run0Rows.map Grid.ofRows
private theorem box23791_15_gram90_run0_eq : (box23791_15_gram88_right.bind (run row23791Orientation.signs 29 0x764176216490712074a994a7948697a497839083986384b263526152605264814281746182618721762173215321802150219460213071203210)) = box23791_15_gram90_run0 := by decide +kernel

private theorem box23791_15_gram90_run : box23791_15_gram88_right.bind (run row23791Orientation.signs 29 0x764176216490712074a994a7948697a497839083986384b263526152605264814281746182618721762173215321802150219460213071203210) = box23791_15_gram90_run0 :=
  box23791_15_gram90_run0_eq

def box23791_15_gram90 : Tree 12 := .close 29 0x764176216490712074a994a7948697a497839083986384b263526152605264814281746182618721762173215321802150219460213071203210
private theorem box23791_15_gram90_checked : box23791_15_gram90.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram90_run (by decide +kernel)

def box23791_15_gram88 : Tree 12 := .split 33 0x84b264814281406184b264814281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b382428184b2b273b382b273b3824281b273b38273217120 1 2 (98583023166304) box23791_15_gram89 box23791_15_gram90
private theorem box23791_15_gram88_checked : box23791_15_gram88.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box23791_15_gram88_run box23791_15_gram88_left_eq box23791_15_gram88_right_eq box23791_15_gram89_checked box23791_15_gram90_checked

private def box23791_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram87_right.bind (run row23791Orientation.signs 32 0xb27384b2b38264814281b27384b2b3824281b27384b2b382428184b24281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b382b273b3824281b273b382b273b3827320))).map Grid.toRows)
private def box23791_15_gram91_run0 : Option (Grid 12) := box23791_15_gram91_run0Rows.map Grid.ofRows
private theorem box23791_15_gram91_run0_eq : (box23791_15_gram87_right.bind (run row23791Orientation.signs 32 0xb27384b2b38264814281b27384b2b3824281b27384b2b382428184b24281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b382b273b3824281b273b382b273b3827320)) = box23791_15_gram91_run0 := by decide +kernel

private def box23791_15_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram91_run0.bind (run row23791Orientation.signs 6 0xb27384b2b38264814281b273))).map Grid.toRows)
private def box23791_15_gram91_run32 : Option (Grid 12) := box23791_15_gram91_run32Rows.map Grid.ofRows
private theorem box23791_15_gram91_run32_eq : (box23791_15_gram91_run0.bind (run row23791Orientation.signs 6 0xb27384b2b38264814281b273)) = box23791_15_gram91_run32 := by decide +kernel

private theorem box23791_15_gram91_run : box23791_15_gram87_right.bind (run row23791Orientation.signs 38 0xb27384b2b38264814281b27384b2b3824281b27384b2b382428184b24281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b382b273b3824281b273b382b273b3827320) = box23791_15_gram91_run32 :=
  run_from_eq row23791Orientation.signs 32 6 0xb27384b2b38264814281b27384b2b3824281b27384b2b382428184b24281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b382b273b3824281b273b382b273b3827320 box23791_15_gram91_run0_eq (box23791_15_gram91_run32_eq)

private def box23791_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram91_run32 0 0 1 2 (98583023166304) false).map Grid.toRows)
private def box23791_15_gram91_left : Option (Grid 12) := box23791_15_gram91_leftRows.map Grid.ofRows
private theorem box23791_15_gram91_left_eq : splitChild? row23791Orientation.signs box23791_15_gram91_run32 0 0 1 2 (98583023166304) false = box23791_15_gram91_left := by decide +kernel

private def box23791_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram91_run32 0 0 1 2 (98583023166304) true).map Grid.toRows)
private def box23791_15_gram91_right : Option (Grid 12) := box23791_15_gram91_rightRows.map Grid.ofRows
private theorem box23791_15_gram91_right_eq : splitChild? row23791Orientation.signs box23791_15_gram91_run32 0 0 1 2 (98583023166304) true = box23791_15_gram91_right := by decide +kernel

private def box23791_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram91_left.bind (run row23791Orientation.signs 32 0x64816471649074a994a7948697a49783908387b284b281326481428174618261806176216490948094a797839083b273986387b284b2b38263526152605281328032648142818761746182614061762173215321502171203210))).map Grid.toRows)
private def box23791_15_gram92_run0 : Option (Grid 12) := box23791_15_gram92_run0Rows.map Grid.ofRows
private theorem box23791_15_gram92_run0_eq : (box23791_15_gram91_left.bind (run row23791Orientation.signs 32 0x64816471649074a994a7948697a49783908387b284b281326481428174618261806176216490948094a797839083b273986387b284b2b38263526152605281328032648142818761746182614061762173215321502171203210)) = box23791_15_gram92_run0 := by decide +kernel

private def box23791_15_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram92_run0.bind (run row23791Orientation.signs 13 0x64816471649074a994a7948697a49783908387b284b281326481))).map Grid.toRows)
private def box23791_15_gram92_run32 : Option (Grid 12) := box23791_15_gram92_run32Rows.map Grid.ofRows
private theorem box23791_15_gram92_run32_eq : (box23791_15_gram92_run0.bind (run row23791Orientation.signs 13 0x64816471649074a994a7948697a49783908387b284b281326481)) = box23791_15_gram92_run32 := by decide +kernel

private theorem box23791_15_gram92_run : box23791_15_gram91_left.bind (run row23791Orientation.signs 45 0x64816471649074a994a7948697a49783908387b284b281326481428174618261806176216490948094a797839083b273986387b284b2b38263526152605281328032648142818761746182614061762173215321502171203210) = box23791_15_gram92_run32 :=
  run_from_eq row23791Orientation.signs 32 13 0x64816471649074a994a7948697a49783908387b284b281326481428174618261806176216490948094a797839083b273986387b284b2b38263526152605281328032648142818761746182614061762173215321502171203210 box23791_15_gram92_run0_eq (box23791_15_gram92_run32_eq)

def box23791_15_gram92 : Tree 12 := .close 45 0x64816471649074a994a7948697a49783908387b284b281326481428174618261806176216490948094a797839083b273986387b284b2b38263526152605281328032648142818761746182614061762173215321502171203210
private theorem box23791_15_gram92_checked : box23791_15_gram92.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram91_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram92_run (by decide +kernel)

private def box23791_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram91_right.bind (run row23791Orientation.signs 32 0x81646493946384b243b2b382813264814281436182614261649094a797839083b2739863975387b284b243b2b38263526152605275328132876174618261406176217321532180215021213071203210))).map Grid.toRows)
private def box23791_15_gram93_run0 : Option (Grid 12) := box23791_15_gram93_run0Rows.map Grid.ofRows
private theorem box23791_15_gram93_run0_eq : (box23791_15_gram91_right.bind (run row23791Orientation.signs 32 0x81646493946384b243b2b382813264814281436182614261649094a797839083b2739863975387b284b243b2b38263526152605275328132876174618261406176217321532180215021213071203210)) = box23791_15_gram93_run0 := by decide +kernel

private def box23791_15_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram93_run0.bind (run row23791Orientation.signs 8 0x81646493946384b243b2b38281326481))).map Grid.toRows)
private def box23791_15_gram93_run32 : Option (Grid 12) := box23791_15_gram93_run32Rows.map Grid.ofRows
private theorem box23791_15_gram93_run32_eq : (box23791_15_gram93_run0.bind (run row23791Orientation.signs 8 0x81646493946384b243b2b38281326481)) = box23791_15_gram93_run32 := by decide +kernel

private theorem box23791_15_gram93_run : box23791_15_gram91_right.bind (run row23791Orientation.signs 40 0x81646493946384b243b2b382813264814281436182614261649094a797839083b2739863975387b284b243b2b38263526152605275328132876174618261406176217321532180215021213071203210) = box23791_15_gram93_run32 :=
  run_from_eq row23791Orientation.signs 32 8 0x81646493946384b243b2b382813264814281436182614261649094a797839083b2739863975387b284b243b2b38263526152605275328132876174618261406176217321532180215021213071203210 box23791_15_gram93_run0_eq (box23791_15_gram93_run32_eq)

def box23791_15_gram93 : Tree 12 := .close 40 0x81646493946384b243b2b382813264814281436182614261649094a797839083b2739863975387b284b243b2b38263526152605275328132876174618261406176217321532180215021213071203210
private theorem box23791_15_gram93_checked : box23791_15_gram93.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram91_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram93_run (by decide +kernel)

def box23791_15_gram91 : Tree 12 := .split 38 0xb27384b2b38264814281b27384b2b3824281b27384b2b382428184b24281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b382b273b3824281b273b382b273b3827320 1 2 (98583023166304) box23791_15_gram92 box23791_15_gram93
private theorem box23791_15_gram91_checked : box23791_15_gram91.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram87_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram91_run box23791_15_gram91_left_eq box23791_15_gram91_right_eq box23791_15_gram92_checked box23791_15_gram93_checked

def box23791_15_gram87 : Tree 12 := .split 5 0x42518421732173207120 0 7 (178993295761789) box23791_15_gram88 box23791_15_gram91
private theorem box23791_15_gram87_checked : box23791_15_gram87.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box23791_15_gram87_run box23791_15_gram87_left_eq box23791_15_gram87_right_eq box23791_15_gram88_checked box23791_15_gram91_checked

private def box23791_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram86_right.bind (run row23791Orientation.signs 2 0x84217320))).map Grid.toRows)
private def box23791_15_gram94_run0 : Option (Grid 12) := box23791_15_gram94_run0Rows.map Grid.ofRows
private theorem box23791_15_gram94_run0_eq : (box23791_15_gram86_right.bind (run row23791Orientation.signs 2 0x84217320)) = box23791_15_gram94_run0 := by decide +kernel

private theorem box23791_15_gram94_run : box23791_15_gram86_right.bind (run row23791Orientation.signs 2 0x84217320) = box23791_15_gram94_run0 :=
  box23791_15_gram94_run0_eq

private def box23791_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram94_run0 0 0 0 7 (199463670353555) false).map Grid.toRows)
private def box23791_15_gram94_left : Option (Grid 12) := box23791_15_gram94_leftRows.map Grid.ofRows
private theorem box23791_15_gram94_left_eq : splitChild? row23791Orientation.signs box23791_15_gram94_run0 0 0 0 7 (199463670353555) false = box23791_15_gram94_left := by decide +kernel

private def box23791_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram94_run0 0 0 0 7 (199463670353555) true).map Grid.toRows)
private def box23791_15_gram94_right : Option (Grid 12) := box23791_15_gram94_rightRows.map Grid.ofRows
private theorem box23791_15_gram94_right_eq : splitChild? row23791Orientation.signs box23791_15_gram94_run0 0 0 0 7 (199463670353555) true = box23791_15_gram94_right := by decide +kernel

private def box23791_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram94_left.bind (run row23791Orientation.signs 10 0xb273b382b273b382b273b382b273b38273217120))).map Grid.toRows)
private def box23791_15_gram95_run0 : Option (Grid 12) := box23791_15_gram95_run0Rows.map Grid.ofRows
private theorem box23791_15_gram95_run0_eq : (box23791_15_gram94_left.bind (run row23791Orientation.signs 10 0xb273b382b273b382b273b382b273b38273217120)) = box23791_15_gram95_run0 := by decide +kernel

private theorem box23791_15_gram95_run : box23791_15_gram94_left.bind (run row23791Orientation.signs 10 0xb273b382b273b382b273b382b273b38273217120) = box23791_15_gram95_run0 :=
  box23791_15_gram95_run0_eq

private def box23791_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram95_run0 0 0 1 2 (98583023166304) false).map Grid.toRows)
private def box23791_15_gram95_left : Option (Grid 12) := box23791_15_gram95_leftRows.map Grid.ofRows
private theorem box23791_15_gram95_left_eq : splitChild? row23791Orientation.signs box23791_15_gram95_run0 0 0 1 2 (98583023166304) false = box23791_15_gram95_left := by decide +kernel

private def box23791_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram95_run0 0 0 1 2 (98583023166304) true).map Grid.toRows)
private def box23791_15_gram95_right : Option (Grid 12) := box23791_15_gram95_rightRows.map Grid.ofRows
private theorem box23791_15_gram95_right_eq : splitChild? row23791Orientation.signs box23791_15_gram95_run0 0 0 1 2 (98583023166304) true = box23791_15_gram95_right := by decide +kernel

private def box23791_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram95_left.bind (run row23791Orientation.signs 32 0x7641649074a994a79783908387b273827481648187619431746082b79186b27387b284b243b2b38281324281876182617621b273986384b2b382b3726352615260528132648142818261425173215321502171203210))).map Grid.toRows)
private def box23791_15_gram96_run0 : Option (Grid 12) := box23791_15_gram96_run0Rows.map Grid.ofRows
private theorem box23791_15_gram96_run0_eq : (box23791_15_gram95_left.bind (run row23791Orientation.signs 32 0x7641649074a994a79783908387b273827481648187619431746082b79186b27387b284b243b2b38281324281876182617621b273986384b2b382b3726352615260528132648142818261425173215321502171203210)) = box23791_15_gram96_run0 := by decide +kernel

private def box23791_15_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram96_run0.bind (run row23791Orientation.signs 11 0x7641649074a994a79783908387b27382748164818761))).map Grid.toRows)
private def box23791_15_gram96_run32 : Option (Grid 12) := box23791_15_gram96_run32Rows.map Grid.ofRows
private theorem box23791_15_gram96_run32_eq : (box23791_15_gram96_run0.bind (run row23791Orientation.signs 11 0x7641649074a994a79783908387b27382748164818761)) = box23791_15_gram96_run32 := by decide +kernel

private theorem box23791_15_gram96_run : box23791_15_gram95_left.bind (run row23791Orientation.signs 43 0x7641649074a994a79783908387b273827481648187619431746082b79186b27387b284b243b2b38281324281876182617621b273986384b2b382b3726352615260528132648142818261425173215321502171203210) = box23791_15_gram96_run32 :=
  run_from_eq row23791Orientation.signs 32 11 0x7641649074a994a79783908387b273827481648187619431746082b79186b27387b284b243b2b38281324281876182617621b273986384b2b382b3726352615260528132648142818261425173215321502171203210 box23791_15_gram96_run0_eq (box23791_15_gram96_run32_eq)

def box23791_15_gram96 : Tree 12 := .close 43 0x7641649074a994a79783908387b273827481648187619431746082b79186b27387b284b243b2b38281324281876182617621b273986384b2b382b3726352615260528132648142818261425173215321502171203210
private theorem box23791_15_gram96_checked : box23791_15_gram96.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram95_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram96_run (by decide +kernel)

private def box23791_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram95_right.bind (run row23791Orientation.signs 15 0x32b7b283b382b37282613210b273b382b372615281327321213071203210))).map Grid.toRows)
private def box23791_15_gram97_run0 : Option (Grid 12) := box23791_15_gram97_run0Rows.map Grid.ofRows
private theorem box23791_15_gram97_run0_eq : (box23791_15_gram95_right.bind (run row23791Orientation.signs 15 0x32b7b283b382b37282613210b273b382b372615281327321213071203210)) = box23791_15_gram97_run0 := by decide +kernel

private theorem box23791_15_gram97_run : box23791_15_gram95_right.bind (run row23791Orientation.signs 15 0x32b7b283b382b37282613210b273b382b372615281327321213071203210) = box23791_15_gram97_run0 :=
  box23791_15_gram97_run0_eq

def box23791_15_gram97 : Tree 12 := .close 15 0x32b7b283b382b37282613210b273b382b372615281327321213071203210
private theorem box23791_15_gram97_checked : box23791_15_gram97.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram95_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram97_run (by decide +kernel)

def box23791_15_gram95 : Tree 12 := .split 10 0xb273b382b273b382b273b382b273b38273217120 1 2 (98583023166304) box23791_15_gram96 box23791_15_gram97
private theorem box23791_15_gram95_checked : box23791_15_gram95.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram94_left = true :=
  Tree.checkToFrom_split_eq box23791_15_gram95_run box23791_15_gram95_left_eq box23791_15_gram95_right_eq box23791_15_gram96_checked box23791_15_gram97_checked

private def box23791_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram94_right.bind (run row23791Orientation.signs 8 0xb273b382b372b273b382b273b3827320))).map Grid.toRows)
private def box23791_15_gram98_run0 : Option (Grid 12) := box23791_15_gram98_run0Rows.map Grid.ofRows
private theorem box23791_15_gram98_run0_eq : (box23791_15_gram94_right.bind (run row23791Orientation.signs 8 0xb273b382b372b273b382b273b3827320)) = box23791_15_gram98_run0 := by decide +kernel

private theorem box23791_15_gram98_run : box23791_15_gram94_right.bind (run row23791Orientation.signs 8 0xb273b382b372b273b382b273b3827320) = box23791_15_gram98_run0 :=
  box23791_15_gram98_run0_eq

private def box23791_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram98_run0 0 0 1 2 (98583023166304) false).map Grid.toRows)
private def box23791_15_gram98_left : Option (Grid 12) := box23791_15_gram98_leftRows.map Grid.ofRows
private theorem box23791_15_gram98_left_eq : splitChild? row23791Orientation.signs box23791_15_gram98_run0 0 0 1 2 (98583023166304) false = box23791_15_gram98_left := by decide +kernel

private def box23791_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_15_gram98_run0 0 0 1 2 (98583023166304) true).map Grid.toRows)
private def box23791_15_gram98_right : Option (Grid 12) := box23791_15_gram98_rightRows.map Grid.ofRows
private theorem box23791_15_gram98_right_eq : splitChild? row23791Orientation.signs box23791_15_gram98_run0 0 0 1 2 (98583023166304) true = box23791_15_gram98_right := by decide +kernel

private def box23791_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram98_left.bind (run row23791Orientation.signs 6 0x32b7b283b382b37282613210))).map Grid.toRows)
private def box23791_15_gram99_run0 : Option (Grid 12) := box23791_15_gram99_run0Rows.map Grid.ofRows
private theorem box23791_15_gram99_run0_eq : (box23791_15_gram98_left.bind (run row23791Orientation.signs 6 0x32b7b283b382b37282613210)) = box23791_15_gram99_run0 := by decide +kernel

private theorem box23791_15_gram99_run : box23791_15_gram98_left.bind (run row23791Orientation.signs 6 0x32b7b283b382b37282613210) = box23791_15_gram99_run0 :=
  box23791_15_gram99_run0_eq

def box23791_15_gram99 : Tree 12 := .close 6 0x32b7b283b382b37282613210
private theorem box23791_15_gram99_checked : box23791_15_gram99.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram98_left = true :=
  Tree.checkToFrom_close_eq box23791_15_gram99_run (by decide +kernel)

private def box23791_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_15_gram98_right.bind (run row23791Orientation.signs 5 0x32b7b283b37282613210))).map Grid.toRows)
private def box23791_15_gram100_run0 : Option (Grid 12) := box23791_15_gram100_run0Rows.map Grid.ofRows
private theorem box23791_15_gram100_run0_eq : (box23791_15_gram98_right.bind (run row23791Orientation.signs 5 0x32b7b283b37282613210)) = box23791_15_gram100_run0 := by decide +kernel

private theorem box23791_15_gram100_run : box23791_15_gram98_right.bind (run row23791Orientation.signs 5 0x32b7b283b37282613210) = box23791_15_gram100_run0 :=
  box23791_15_gram100_run0_eq

def box23791_15_gram100 : Tree 12 := .close 5 0x32b7b283b37282613210
private theorem box23791_15_gram100_checked : box23791_15_gram100.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram98_right = true :=
  Tree.checkToFrom_close_eq box23791_15_gram100_run (by decide +kernel)

def box23791_15_gram98 : Tree 12 := .split 8 0xb273b382b372b273b382b273b3827320 1 2 (98583023166304) box23791_15_gram99 box23791_15_gram100
private theorem box23791_15_gram98_checked : box23791_15_gram98.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram94_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram98_run box23791_15_gram98_left_eq box23791_15_gram98_right_eq box23791_15_gram99_checked box23791_15_gram100_checked

def box23791_15_gram94 : Tree 12 := .split 2 0x84217320 0 7 (199463670353555) box23791_15_gram95 box23791_15_gram98
private theorem box23791_15_gram94_checked : box23791_15_gram94.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram86_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram94_run box23791_15_gram94_left_eq box23791_15_gram94_right_eq box23791_15_gram95_checked box23791_15_gram98_checked

def box23791_15_gram86 : Tree 12 := .split 32 0x54818261806142518132b28182618532813282613210615260528132826173215021213071203210813282612130321061528132213032102130321021303210 0 7 (189228483057672) box23791_15_gram87 box23791_15_gram94
theorem box23791_15_gram86_checked : box23791_15_gram86.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram74_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram86_run box23791_15_gram86_left_eq box23791_15_gram86_right_eq box23791_15_gram87_checked box23791_15_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
