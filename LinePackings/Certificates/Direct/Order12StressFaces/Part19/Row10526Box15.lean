module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box15.box10526_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box15.box10526_15_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box15.box10526_15_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box15.box10526_15_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box15.box10526_15_gram24

/-! # Gram checks for row 10526 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10526_15_gram6 : Tree 12 := .split 2 0xb073b374 3 4 (77154861407511) box10526_15_gram7 box10526_15_gram12
private theorem box10526_15_gram6_checked : box10526_15_gram6.checkToFrom row10526Orientation.signs (fun _ => false) box10526_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box10526_15_gram6_run box10526_15_gram6_left_eq box10526_15_gram6_right_eq box10526_15_gram7_checked box10526_15_gram12_checked

def box10526_15_gram5 : Tree 12 := .split 3 0xa041a1838143 4 7 (-72610256770087) box10526_15_gram6 box10526_15_gram23
private theorem box10526_15_gram5_checked : box10526_15_gram5.checkToFrom row10526Orientation.signs (fun _ => false) box10526_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box10526_15_gram5_run box10526_15_gram5_left_eq box10526_15_gram5_right_eq box10526_15_gram6_checked box10526_15_gram23_checked

def box10526_15_gram4 : Tree 12 := .split 21 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804031 3 4 (101006904872563) box10526_15_gram5 box10526_15_gram24
private theorem box10526_15_gram4_checked : box10526_15_gram4.checkToFrom row10526Orientation.signs (fun _ => false) box10526_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box10526_15_gram4_run box10526_15_gram4_left_eq box10526_15_gram4_right_eq box10526_15_gram5_checked box10526_15_gram24_checked

def box10526_15_gram0 : Tree 12 := .split 5 0x2130a083726390633260 4 7 (-115344141586572) box10526_15_gram1 box10526_15_gram4
private theorem box10526_15_gram0_checked : box10526_15_gram0.checkToFrom row10526Orientation.signs (fun _ => false) box10526_15_start = true :=
  Tree.checkToFrom_split_eq box10526_15_gram0_run box10526_15_gram0_left_eq box10526_15_gram0_right_eq box10526_15_gram1_checked box10526_15_gram4_checked

def box10526_15 : CoherenceTree 12 := .box box10526_15_gram0

theorem box10526_15_checked : box10526_15.withAngles row10526Pattern row10526Orientation.signs row10526Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10526Pattern) (s := row10526Orientation.signs) (cuts := row10526Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box10526_15_gram0)
    box10526_15_start_eq box10526_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
