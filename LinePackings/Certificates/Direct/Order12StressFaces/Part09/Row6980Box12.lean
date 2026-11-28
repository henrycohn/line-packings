module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.box6980_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.box6980_12_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.box6980_12_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.box6980_12_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.box6980_12_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.box6980_12_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.box6980_12_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.box6980_12_gram86

/-! # Gram checks for row 6980 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box6980_12_gram26 : Tree 12 := .split 10 0x4210217072517483608386737063875376536153 1 5 (-9727852714334) box6980_12_gram27 box6980_12_gram50
private theorem box6980_12_gram26_checked : box6980_12_gram26.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box6980_12_gram26_run box6980_12_gram26_left_eq box6980_12_gram26_right_eq box6980_12_gram27_checked box6980_12_gram50_checked

def box6980_12_gram24 : Tree 12 := .split 1 0x4031 3 5 (-102555490211516) box6980_12_gram25 box6980_12_gram26
private theorem box6980_12_gram24_checked : box6980_12_gram24.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram24_run box6980_12_gram24_left_eq box6980_12_gram24_right_eq box6980_12_gram25_checked box6980_12_gram26_checked

def box6980_12_gram23 : Tree 12 := .split 5 0x81635361867365215163 3 4 (70224855844273) box6980_12_gram24 box6980_12_gram61
private theorem box6980_12_gram23_checked : box6980_12_gram23.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram23_run box6980_12_gram23_left_eq box6980_12_gram23_right_eq box6980_12_gram24_checked box6980_12_gram61_checked

def box6980_12_gram22 : Tree 12 := .split 0 0x0 3 5 (-77974044981311) box6980_12_gram23 box6980_12_gram64
private theorem box6980_12_gram22_checked : box6980_12_gram22.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram22_run box6980_12_gram22_left_eq box6980_12_gram22_right_eq box6980_12_gram23_checked box6980_12_gram64_checked

def box6980_12_gram21 : Tree 12 := .split 2 0x64314031 1 5 (26322305054475) box6980_12_gram22 box6980_12_gram85
private theorem box6980_12_gram21_checked : box6980_12_gram21.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram21_run box6980_12_gram21_left_eq box6980_12_gram21_right_eq box6980_12_gram22_checked box6980_12_gram85_checked

def box6980_12_gram20 : Tree 12 := .split 19 0x2130321072613261762121303210326121303210326121303210326121303210547132612130 3 4 (113861550204089) box6980_12_gram21 box6980_12_gram86
private theorem box6980_12_gram20_checked : box6980_12_gram20.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box6980_12_gram20_run box6980_12_gram20_left_eq box6980_12_gram20_right_eq box6980_12_gram21_checked box6980_12_gram86_checked

def box6980_12_gram0 : Tree 12 := .split 1 0x9586 1 5 (-34124096787778) box6980_12_gram1 box6980_12_gram20
private theorem box6980_12_gram0_checked : box6980_12_gram0.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_start = true :=
  Tree.checkToFrom_split_eq box6980_12_gram0_run box6980_12_gram0_left_eq box6980_12_gram0_right_eq box6980_12_gram1_checked box6980_12_gram20_checked

def box6980_12 : CoherenceTree 12 := .box box6980_12_gram0

theorem box6980_12_checked : box6980_12.withAngles row6980Pattern row6980Orientation.signs row6980Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6980Pattern) (s := row6980Orientation.signs) (cuts := row6980Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box6980_12_gram0)
    box6980_12_start_eq box6980_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
