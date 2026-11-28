module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.box27785_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.box27785_11_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.box27785_11_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.box27785_11_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.box27785_11_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.box27785_11_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.box27785_11_gram60

/-! # Gram checks for row 27785 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27785_11_gram36 : Tree 12 := .split 1 0xa784 3 4 (106326709706992) box27785_11_gram37 box27785_11_gram46
private theorem box27785_11_gram36_checked : box27785_11_gram36.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box27785_11_gram36_run box27785_11_gram36_left_eq box27785_11_gram36_right_eq box27785_11_gram37_checked box27785_11_gram46_checked

def box27785_11_gram22 : Tree 12 := .split 2 0xb493b384 4 8 (-87885983245268) box27785_11_gram23 box27785_11_gram36
private theorem box27785_11_gram22_checked : box27785_11_gram22.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box27785_11_gram22_run box27785_11_gram22_left_eq box27785_11_gram22_right_eq box27785_11_gram23_checked box27785_11_gram36_checked

def box27785_11_gram12 : Tree 12 := .split 0 0x0 3 4 (87241604492386) box27785_11_gram13 box27785_11_gram22
private theorem box27785_11_gram12_checked : box27785_11_gram12.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box27785_11_gram12_run box27785_11_gram12_left_eq box27785_11_gram12_right_eq box27785_11_gram13_checked box27785_11_gram22_checked

def box27785_11_gram11 : Tree 12 := .split 0 0x0 4 8 (-67089312298545) box27785_11_gram12 box27785_11_gram59
private theorem box27785_11_gram11_checked : box27785_11_gram11.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box27785_11_gram11_run box27785_11_gram11_left_eq box27785_11_gram11_right_eq box27785_11_gram12_checked box27785_11_gram59_checked

def box27785_11_gram10 : Tree 12 := .split 0 0x0 3 4 (125411814921599) box27785_11_gram11 box27785_11_gram60
private theorem box27785_11_gram10_checked : box27785_11_gram10.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27785_11_gram10_run box27785_11_gram10_left_eq box27785_11_gram10_right_eq box27785_11_gram11_checked box27785_11_gram60_checked

def box27785_11_gram0 : Tree 12 := .split 9 0x321076b2b27676b284302130b27682714390 4 8 (-108682654191991) box27785_11_gram1 box27785_11_gram10
private theorem box27785_11_gram0_checked : box27785_11_gram0.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_start = true :=
  Tree.checkToFrom_split_eq box27785_11_gram0_run box27785_11_gram0_left_eq box27785_11_gram0_right_eq box27785_11_gram1_checked box27785_11_gram10_checked

def box27785_11 : CoherenceTree 12 := .box box27785_11_gram0

theorem box27785_11_checked : box27785_11.withAngles row27785Pattern row27785Orientation.signs row27785Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27785Pattern) (s := row27785Orientation.signs) (cuts := row27785Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27785_11_gram0)
    box27785_11_start_eq box27785_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
