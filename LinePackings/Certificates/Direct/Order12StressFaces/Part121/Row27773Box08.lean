module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box08.box27773_8_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box08.box27773_8_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box08.box27773_8_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box08.box27773_8_gram40

/-! # Gram checks for row 27773 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27773_8_gram2 : Tree 12 := .split 2 0xa2878271 0 5 (71693881273668) box27773_8_gram3 box27773_8_gram6
private theorem box27773_8_gram2_checked : box27773_8_gram2.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27773_8_gram2_run box27773_8_gram2_left_eq box27773_8_gram2_right_eq box27773_8_gram3_checked box27773_8_gram6_checked

def box27773_8_gram1 : Tree 12 := .split 0 0x0 1 2 (87516924846800) box27773_8_gram2 box27773_8_gram31
private theorem box27773_8_gram1_checked : box27773_8_gram1.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27773_8_gram1_run box27773_8_gram1_left_eq box27773_8_gram1_right_eq box27773_8_gram2_checked box27773_8_gram31_checked

def box27773_8_gram0 : Tree 12 := .split 7 0x213032102130a6b4b7649264a781 0 5 (116833522949415) box27773_8_gram1 box27773_8_gram40
private theorem box27773_8_gram0_checked : box27773_8_gram0.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_start = true :=
  Tree.checkToFrom_split_eq box27773_8_gram0_run box27773_8_gram0_left_eq box27773_8_gram0_right_eq box27773_8_gram1_checked box27773_8_gram40_checked

def box27773_8 : CoherenceTree 12 := .box box27773_8_gram0

theorem box27773_8_checked : box27773_8.withAngles row27773Pattern row27773Orientation.signs row27773Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27773Pattern) (s := row27773Orientation.signs) (cuts := row27773Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27773_8_gram0)
    box27773_8_start_eq box27773_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
