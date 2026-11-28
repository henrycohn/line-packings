module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box07.box27785_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box07.box27785_7_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box07.box27785_7_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box07.box27785_7_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box07.box27785_7_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box07.box27785_7_gram44

/-! # Gram checks for row 27785 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27785_7_gram18 : Tree 12 := .split 3 0xb193b3849143 4 8 (-86032437213847) box27785_7_gram19 box27785_7_gram28
private theorem box27785_7_gram18_checked : box27785_7_gram18.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box27785_7_gram18_run box27785_7_gram18_left_eq box27785_7_gram18_right_eq box27785_7_gram19_checked box27785_7_gram28_checked

def box27785_7_gram12 : Tree 12 := .split 0 0x0 3 4 (85818621624834) box27785_7_gram13 box27785_7_gram18
private theorem box27785_7_gram12_checked : box27785_7_gram12.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box27785_7_gram12_run box27785_7_gram12_left_eq box27785_7_gram12_right_eq box27785_7_gram13_checked box27785_7_gram18_checked

def box27785_7_gram11 : Tree 12 := .split 1 0x5431 4 8 (-64403825300158) box27785_7_gram12 box27785_7_gram43
private theorem box27785_7_gram11_checked : box27785_7_gram11.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box27785_7_gram11_run box27785_7_gram11_left_eq box27785_7_gram11_right_eq box27785_7_gram12_checked box27785_7_gram43_checked

def box27785_7_gram10 : Tree 12 := .split 0 0x0 3 4 (125622403647249) box27785_7_gram11 box27785_7_gram44
private theorem box27785_7_gram10_checked : box27785_7_gram10.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27785_7_gram10_run box27785_7_gram10_left_eq box27785_7_gram10_right_eq box27785_7_gram11_checked box27785_7_gram44_checked

def box27785_7_gram0 : Tree 12 := .split 12 0x76b221303210b27676b284302130321064b7827143902130 4 8 (-107661049127536) box27785_7_gram1 box27785_7_gram10
private theorem box27785_7_gram0_checked : box27785_7_gram0.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_start = true :=
  Tree.checkToFrom_split_eq box27785_7_gram0_run box27785_7_gram0_left_eq box27785_7_gram0_right_eq box27785_7_gram1_checked box27785_7_gram10_checked

def box27785_7 : CoherenceTree 12 := .box box27785_7_gram0

theorem box27785_7_checked : box27785_7.withAngles row27785Pattern row27785Orientation.signs row27785Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27785Pattern) (s := row27785Orientation.signs) (cuts := row27785Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27785_7_gram0)
    box27785_7_start_eq box27785_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
