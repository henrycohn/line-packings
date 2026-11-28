module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.box27679_0_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.box27679_0_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.box27679_0_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.box27679_0_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.box27679_0_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.box27679_0_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.box27679_0_gram108

/-! # Gram checks for row 27679 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27679_0_gram11 : Tree 12 := .split 2 0xb3847341 1 7 (-146227640406683) box27679_0_gram12 box27679_0_gram13
private theorem box27679_0_gram11_checked : box27679_0_gram11.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram11_run box27679_0_gram11_left_eq box27679_0_gram11_right_eq box27679_0_gram12_checked box27679_0_gram13_checked

def box27679_0_gram1 : Tree 12 := .split 1 0x8271 3 4 (122461523356815) box27679_0_gram2 box27679_0_gram11
private theorem box27679_0_gram1_checked : box27679_0_gram1.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram1_run box27679_0_gram1_left_eq box27679_0_gram1_right_eq box27679_0_gram2_checked box27679_0_gram11_checked

def box27679_0_gram59 : Tree 12 := .split 1 0x8271 3 4 (163309421201130) box27679_0_gram60 box27679_0_gram91
private theorem box27679_0_gram59_checked : box27679_0_gram59.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram58_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram59_run box27679_0_gram59_left_eq box27679_0_gram59_right_eq box27679_0_gram60_checked box27679_0_gram91_checked

def box27679_0_gram58 : Tree 12 := .split 2 0x9140b384 1 7 (-57815798851501) box27679_0_gram59 box27679_0_gram108
private theorem box27679_0_gram58_checked : box27679_0_gram58.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram40_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram58_run box27679_0_gram58_left_eq box27679_0_gram58_right_eq box27679_0_gram59_checked box27679_0_gram108_checked

def box27679_0_gram40 : Tree 12 := .split 0 0x0 3 4 (122461523356815) box27679_0_gram41 box27679_0_gram58
private theorem box27679_0_gram40_checked : box27679_0_gram40.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram40_run box27679_0_gram40_left_eq box27679_0_gram40_right_eq box27679_0_gram41_checked box27679_0_gram58_checked

def box27679_0_gram0 : Tree 12 := .split 5 0x32107563716385314390 1 7 (-102021719629092) box27679_0_gram1 box27679_0_gram40
private theorem box27679_0_gram0_checked : box27679_0_gram0.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_start = true :=
  Tree.checkToFrom_split_eq box27679_0_gram0_run box27679_0_gram0_left_eq box27679_0_gram0_right_eq box27679_0_gram1_checked box27679_0_gram40_checked

def box27679_0 : CoherenceTree 12 := .box box27679_0_gram0

theorem box27679_0_checked : box27679_0.withAngles row27679Pattern row27679Orientation.signs row27679Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27679Pattern) (s := row27679Orientation.signs) (cuts := row27679Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27679_0_gram0)
    box27679_0_start_eq box27679_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
