module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box13.box27785_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box13.box27785_13_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box13.box27785_13_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box13.box27785_13_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box13.box27785_13_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box13.box27785_13_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box13.box27785_13_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box13.box27785_13_gram68

/-! # Gram checks for row 27785 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27785_13_gram52 : Tree 12 := .split 8 0xa19797b454a3b4939143a04390434031 4 8 (-78611060725970) box27785_13_gram53 box27785_13_gram60
private theorem box27785_13_gram52_checked : box27785_13_gram52.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box27785_13_gram52_run box27785_13_gram52_left_eq box27785_13_gram52_right_eq box27785_13_gram53_checked box27785_13_gram60_checked

def box27785_13_gram42 : Tree 12 := .split 1 0xa784 3 4 (106609948696894) box27785_13_gram43 box27785_13_gram52
private theorem box27785_13_gram42_checked : box27785_13_gram42.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box27785_13_gram42_run box27785_13_gram42_left_eq box27785_13_gram42_right_eq box27785_13_gram43_checked box27785_13_gram52_checked

def box27785_13_gram26 : Tree 12 := .split 2 0xb493b384 4 8 (-88796814450698) box27785_13_gram27 box27785_13_gram42
private theorem box27785_13_gram26_checked : box27785_13_gram26.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box27785_13_gram26_run box27785_13_gram26_left_eq box27785_13_gram26_right_eq box27785_13_gram27_checked box27785_13_gram42_checked

def box27785_13_gram12 : Tree 12 := .split 0 0x0 3 4 (87945217853119) box27785_13_gram13 box27785_13_gram26
private theorem box27785_13_gram12_checked : box27785_13_gram12.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box27785_13_gram12_run box27785_13_gram12_left_eq box27785_13_gram12_right_eq box27785_13_gram13_checked box27785_13_gram26_checked

def box27785_13_gram11 : Tree 12 := .split 0 0x0 4 8 (-68425307001241) box27785_13_gram12 box27785_13_gram67
private theorem box27785_13_gram11_checked : box27785_13_gram11.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box27785_13_gram11_run box27785_13_gram11_left_eq box27785_13_gram11_right_eq box27785_13_gram12_checked box27785_13_gram67_checked

def box27785_13_gram10 : Tree 12 := .split 0 0x0 3 4 (125274679540669) box27785_13_gram11 box27785_13_gram68
private theorem box27785_13_gram10_checked : box27785_13_gram10.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27785_13_gram10_run box27785_13_gram10_left_eq box27785_13_gram10_right_eq box27785_13_gram11_checked box27785_13_gram68_checked

def box27785_13_gram0 : Tree 12 := .split 15 0x32102130321076b221303210b27676b221308430321042b7b27682714390 4 8 (-109168321900154) box27785_13_gram1 box27785_13_gram10
private theorem box27785_13_gram0_checked : box27785_13_gram0.checkToFrom row27785Orientation.signs (fun _ => false) box27785_13_start = true :=
  Tree.checkToFrom_split_eq box27785_13_gram0_run box27785_13_gram0_left_eq box27785_13_gram0_right_eq box27785_13_gram1_checked box27785_13_gram10_checked

def box27785_13 : CoherenceTree 12 := .box box27785_13_gram0

theorem box27785_13_checked : box27785_13.withAngles row27785Pattern row27785Orientation.signs row27785Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27785Pattern) (s := row27785Orientation.signs) (cuts := row27785Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27785_13_gram0)
    box27785_13_start_eq box27785_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
