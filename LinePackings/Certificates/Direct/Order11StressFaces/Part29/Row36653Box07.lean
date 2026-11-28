module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.box36653_7_gram2
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.box36653_7_gram45
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.box36653_7_gram121
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.box36653_7_gram159
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.box36653_7_gram178
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.box36653_7_gram228
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.box36653_7_gram249
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.box36653_7_gram305
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.box36653_7_gram365
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.box36653_7_gram413
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.box36653_7_gram464

/-! # Gram checks for row 36653 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36653_7_gram1 : Tree 11 := .split 2 0x21505320 0 8 (96285739566504) box36653_7_gram2 box36653_7_gram45
private theorem box36653_7_gram1_checked : box36653_7_gram1.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram1_run box36653_7_gram1_left_eq box36653_7_gram1_right_eq box36653_7_gram2_checked box36653_7_gram45_checked

def box36653_7_gram158 : Tree 11 := .split 0 0x0 0 8 (45600282120599) box36653_7_gram159 box36653_7_gram178
private theorem box36653_7_gram158_checked : box36653_7_gram158.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram120_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram158_run box36653_7_gram158_left_eq box36653_7_gram158_right_eq box36653_7_gram159_checked box36653_7_gram178_checked

def box36653_7_gram120 : Tree 11 := .split 0 0x0 0 5 (146971197012409) box36653_7_gram121 box36653_7_gram158
private theorem box36653_7_gram120_checked : box36653_7_gram120.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram119_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram120_run box36653_7_gram120_left_eq box36653_7_gram120_right_eq box36653_7_gram121_checked box36653_7_gram158_checked

def box36653_7_gram227 : Tree 11 := .split 0 0x0 0 5 (146971197012409) box36653_7_gram228 box36653_7_gram249
private theorem box36653_7_gram227_checked : box36653_7_gram227.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram119_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram227_run box36653_7_gram227_left_eq box36653_7_gram227_right_eq box36653_7_gram228_checked box36653_7_gram249_checked

def box36653_7_gram119 : Tree 11 := .split 0 0x0 5 8 (-96285739566505) box36653_7_gram120 box36653_7_gram227
private theorem box36653_7_gram119_checked : box36653_7_gram119.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram118_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram119_run box36653_7_gram119_left_eq box36653_7_gram119_right_eq box36653_7_gram120_checked box36653_7_gram227_checked

def box36653_7_gram412 : Tree 11 := .split 1 0x4051 0 8 (146971197012409) box36653_7_gram413 box36653_7_gram464
private theorem box36653_7_gram412_checked : box36653_7_gram412.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram364_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram412_run box36653_7_gram412_left_eq box36653_7_gram412_right_eq box36653_7_gram413_checked box36653_7_gram464_checked

def box36653_7_gram364 : Tree 11 := .split 0 0x0 0 5 (146971197012409) box36653_7_gram365 box36653_7_gram412
private theorem box36653_7_gram364_checked : box36653_7_gram364.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram304_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram364_run box36653_7_gram364_left_eq box36653_7_gram364_right_eq box36653_7_gram365_checked box36653_7_gram412_checked

def box36653_7_gram304 : Tree 11 := .split 0 0x0 5 8 (-96285739566505) box36653_7_gram305 box36653_7_gram364
private theorem box36653_7_gram304_checked : box36653_7_gram304.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram118_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram304_run box36653_7_gram304_left_eq box36653_7_gram304_right_eq box36653_7_gram305_checked box36653_7_gram364_checked

def box36653_7_gram118 : Tree 11 := .split 1 0x4051 0 8 (96285739566504) box36653_7_gram119 box36653_7_gram304
private theorem box36653_7_gram118_checked : box36653_7_gram118.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram118_run box36653_7_gram118_left_eq box36653_7_gram118_right_eq box36653_7_gram119_checked box36653_7_gram304_checked

def box36653_7_gram0 : Tree 11 := .split 3 0x3260603254a1 0 5 (96285739566504) box36653_7_gram1 box36653_7_gram118
private theorem box36653_7_gram0_checked : box36653_7_gram0.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_start = true :=
  Tree.checkToFrom_split_eq box36653_7_gram0_run box36653_7_gram0_left_eq box36653_7_gram0_right_eq box36653_7_gram1_checked box36653_7_gram118_checked

def box36653_7 : CoherenceTree 11 := .box box36653_7_gram0

theorem box36653_7_checked : box36653_7.withAngles row36653Pattern row36653Orientation.signs row36653Cuts
    (fun _ _ => false) (197226789392319, 197656654458315) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36653Pattern) (s := row36653Orientation.signs) (cuts := row36653Cuts)
    (finish := (fun _ _ => false)) (b := (197226789392319, 197656654458315)) (t := box36653_7_gram0)
    box36653_7_start_eq box36653_7_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
