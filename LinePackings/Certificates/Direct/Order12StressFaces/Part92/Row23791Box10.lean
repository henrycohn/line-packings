module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box10.box23791_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box10.box23791_10_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box10.box23791_10_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box10.box23791_10_gram44

/-! # Gram checks for row 23791 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23791_10_gram1 : Tree 12 := .split 5 0x70823210213032102160 0 7 (81005721098236) box23791_10_gram2 box23791_10_gram5
private theorem box23791_10_gram1_checked : box23791_10_gram1.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box23791_10_gram1_run box23791_10_gram1_left_eq box23791_10_gram1_right_eq box23791_10_gram2_checked box23791_10_gram5_checked

def box23791_10_gram32 : Tree 12 := .split 0 0x0 0 7 (165569680346373) box23791_10_gram33 box23791_10_gram44
private theorem box23791_10_gram32_checked : box23791_10_gram32.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box23791_10_gram32_run box23791_10_gram32_left_eq box23791_10_gram32_right_eq box23791_10_gram33_checked box23791_10_gram44_checked

def box23791_10_gram0 : Tree 12 := .split 1 0x7382 0 7 (123287682577972) box23791_10_gram1 box23791_10_gram32
private theorem box23791_10_gram0_checked : box23791_10_gram0.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_start = true :=
  Tree.checkToFrom_split_eq box23791_10_gram0_run box23791_10_gram0_left_eq box23791_10_gram0_right_eq box23791_10_gram1_checked box23791_10_gram32_checked

def box23791_10 : CoherenceTree 12 := .box box23791_10_gram0

theorem box23791_10_checked : box23791_10.withAngles row23791Pattern row23791Orientation.signs row23791Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23791Pattern) (s := row23791Orientation.signs) (cuts := row23791Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box23791_10_gram0)
    box23791_10_start_eq box23791_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
