module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box15.box23791_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box15.box23791_15_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box15.box23791_15_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box15.box23791_15_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box15.box23791_15_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box15.box23791_15_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box15.box23791_15_gram86

/-! # Gram checks for row 23791 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23791_15_gram3 : Tree 12 := .split 0 0x0 1 2 (89422336404581) box23791_15_gram4 box23791_15_gram25
private theorem box23791_15_gram3_checked : box23791_15_gram3.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram3_run box23791_15_gram3_left_eq box23791_15_gram3_right_eq box23791_15_gram4_checked box23791_15_gram25_checked

def box23791_15_gram1 : Tree 12 := .split 11 0x80617082615232102130321021303210216021303210 0 7 (86876681391933) box23791_15_gram2 box23791_15_gram3
private theorem box23791_15_gram1_checked : box23791_15_gram1.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box23791_15_gram1_run box23791_15_gram1_left_eq box23791_15_gram1_right_eq box23791_15_gram2_checked box23791_15_gram3_checked

def box23791_15_gram45 : Tree 12 := .split 0 0x0 1 2 (89422336404581) box23791_15_gram46 box23791_15_gram59
private theorem box23791_15_gram45_checked : box23791_15_gram45.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box23791_15_gram45_run box23791_15_gram45_left_eq box23791_15_gram45_right_eq box23791_15_gram46_checked box23791_15_gram59_checked

def box23791_15_gram74 : Tree 12 := .split 0 0x0 1 2 (89422336404581) box23791_15_gram75 box23791_15_gram86
private theorem box23791_15_gram74_checked : box23791_15_gram74.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram74_run box23791_15_gram74_left_eq box23791_15_gram74_right_eq box23791_15_gram75_checked box23791_15_gram86_checked

def box23791_15_gram44 : Tree 12 := .split 0 0x0 0 7 (168758108465906) box23791_15_gram45 box23791_15_gram74
private theorem box23791_15_gram44_checked : box23791_15_gram44.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box23791_15_gram44_run box23791_15_gram44_left_eq box23791_15_gram44_right_eq box23791_15_gram45_checked box23791_15_gram74_checked

def box23791_15_gram0 : Tree 12 := .split 1 0x7382 0 7 (127817359282374) box23791_15_gram1 box23791_15_gram44
private theorem box23791_15_gram0_checked : box23791_15_gram0.checkToFrom row23791Orientation.signs (fun _ => false) box23791_15_start = true :=
  Tree.checkToFrom_split_eq box23791_15_gram0_run box23791_15_gram0_left_eq box23791_15_gram0_right_eq box23791_15_gram1_checked box23791_15_gram44_checked

def box23791_15 : CoherenceTree 12 := .box box23791_15_gram0

theorem box23791_15_checked : box23791_15.withAngles row23791Pattern row23791Orientation.signs row23791Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23791Pattern) (s := row23791Orientation.signs) (cuts := row23791Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box23791_15_gram0)
    box23791_15_start_eq box23791_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
