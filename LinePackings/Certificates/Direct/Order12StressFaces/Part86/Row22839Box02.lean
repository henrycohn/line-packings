module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box02.box22839_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box02.box22839_2_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box02.box22839_2_gram38

/-! # Gram checks for row 22839 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22839_2_gram16 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 4 5 (158793572483719) box22839_2_gram17 box22839_2_gram38
private theorem box22839_2_gram16_checked : box22839_2_gram16.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box22839_2_gram16_run box22839_2_gram16_left_eq box22839_2_gram16_right_eq box22839_2_gram17_checked box22839_2_gram38_checked

def box22839_2_gram0 : Tree 12 := .split 11 0x98a321303210b8a9a398b9a6a0932153857185316490 4 5 (112690954108126) box22839_2_gram1 box22839_2_gram16
private theorem box22839_2_gram0_checked : box22839_2_gram0.checkToFrom row22839Orientation.signs (fun _ => false) box22839_2_start = true :=
  Tree.checkToFrom_split_eq box22839_2_gram0_run box22839_2_gram0_left_eq box22839_2_gram0_right_eq box22839_2_gram1_checked box22839_2_gram16_checked

def box22839_2 : CoherenceTree 12 := .box box22839_2_gram0

theorem box22839_2_checked : box22839_2.withAngles row22839Pattern row22839Orientation.signs row22839Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22839Pattern) (s := row22839Orientation.signs) (cuts := row22839Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box22839_2_gram0)
    box22839_2_start_eq box22839_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
