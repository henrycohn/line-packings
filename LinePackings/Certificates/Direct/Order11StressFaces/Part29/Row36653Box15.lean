module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram2
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram80
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram147
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram197
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram259
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram307
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram313
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram340
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram370
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram414
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram445
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram467
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram488
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram511
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram536
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram583
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram598
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram643
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram675
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram702
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram721
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.box36653_15_gram760

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36653_15_gram79 : Tree 11 := .split 0 0x0 5 8 (-102866451440838) box36653_15_gram80 box36653_15_gram147
private theorem box36653_15_gram79_checked : box36653_15_gram79.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram79_run box36653_15_gram79_left_eq box36653_15_gram79_right_eq box36653_15_gram80_checked box36653_15_gram147_checked

def box36653_15_gram1 : Tree 11 := .split 2 0x40515320 0 8 (102866451440838) box36653_15_gram2 box36653_15_gram79
private theorem box36653_15_gram1_checked : box36653_15_gram1.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram1_run box36653_15_gram1_left_eq box36653_15_gram1_right_eq box36653_15_gram2_checked box36653_15_gram79_checked

def box36653_15_gram312 : Tree 11 := .split 0 0x0 0 5 (176538294099918) box36653_15_gram313 box36653_15_gram340
private theorem box36653_15_gram312_checked : box36653_15_gram312.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram306_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram312_run box36653_15_gram312_left_eq box36653_15_gram312_right_eq box36653_15_gram313_checked box36653_15_gram340_checked

def box36653_15_gram306 : Tree 11 := .split 0 0x0 5 8 (-151981013213558) box36653_15_gram307 box36653_15_gram312
private theorem box36653_15_gram306_checked : box36653_15_gram306.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram258_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram306_run box36653_15_gram306_left_eq box36653_15_gram306_right_eq box36653_15_gram307_checked box36653_15_gram312_checked

def box36653_15_gram258 : Tree 11 := .split 0 0x0 0 8 (53751889668118) box36653_15_gram259 box36653_15_gram306
private theorem box36653_15_gram258_checked : box36653_15_gram258.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram196_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram258_run box36653_15_gram258_left_eq box36653_15_gram258_right_eq box36653_15_gram259_checked box36653_15_gram306_checked

def box36653_15_gram196 : Tree 11 := .split 0 0x0 0 5 (151981013213558) box36653_15_gram197 box36653_15_gram258
private theorem box36653_15_gram196_checked : box36653_15_gram196.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram195_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram196_run box36653_15_gram196_left_eq box36653_15_gram196_right_eq box36653_15_gram197_checked box36653_15_gram258_checked

def box36653_15_gram466 : Tree 11 := .split 0 0x0 0 8 (78309170554478) box36653_15_gram467 box36653_15_gram488
private theorem box36653_15_gram466_checked : box36653_15_gram466.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram444_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram466_run box36653_15_gram466_left_eq box36653_15_gram466_right_eq box36653_15_gram467_checked box36653_15_gram488_checked

def box36653_15_gram444 : Tree 11 := .split 0 0x0 0 5 (176538294099918) box36653_15_gram445 box36653_15_gram466
private theorem box36653_15_gram444_checked : box36653_15_gram444.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram443_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram444_run box36653_15_gram444_left_eq box36653_15_gram444_right_eq box36653_15_gram445_checked box36653_15_gram466_checked

def box36653_15_gram443 : Tree 11 := .split 0 0x0 5 8 (-53751889668118) box36653_15_gram444 box36653_15_gram511
private theorem box36653_15_gram443_checked : box36653_15_gram443.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram413_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram443_run box36653_15_gram443_left_eq box36653_15_gram443_right_eq box36653_15_gram444_checked box36653_15_gram511_checked

def box36653_15_gram413 : Tree 11 := .split 0 0x0 0 8 (53751889668118) box36653_15_gram414 box36653_15_gram443
private theorem box36653_15_gram413_checked : box36653_15_gram413.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram369_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram413_run box36653_15_gram413_left_eq box36653_15_gram413_right_eq box36653_15_gram414_checked box36653_15_gram443_checked

def box36653_15_gram369 : Tree 11 := .split 0 0x0 0 5 (151981013213558) box36653_15_gram370 box36653_15_gram413
private theorem box36653_15_gram369_checked : box36653_15_gram369.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram195_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram369_run box36653_15_gram369_left_eq box36653_15_gram369_right_eq box36653_15_gram370_checked box36653_15_gram413_checked

def box36653_15_gram195 : Tree 11 := .split 0 0x0 5 8 (-102866451440838) box36653_15_gram196 box36653_15_gram369
private theorem box36653_15_gram195_checked : box36653_15_gram195.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram194_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram195_run box36653_15_gram195_left_eq box36653_15_gram195_right_eq box36653_15_gram196_checked box36653_15_gram369_checked

def box36653_15_gram535 : Tree 11 := .split 0 0x0 0 5 (151981013213558) box36653_15_gram536 box36653_15_gram583
private theorem box36653_15_gram535_checked : box36653_15_gram535.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram534_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram535_run box36653_15_gram535_left_eq box36653_15_gram535_right_eq box36653_15_gram536_checked box36653_15_gram583_checked

def box36653_15_gram597 : Tree 11 := .split 1 0x5320 0 8 (151981013213558) box36653_15_gram598 box36653_15_gram643
private theorem box36653_15_gram597_checked : box36653_15_gram597.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram596_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram597_run box36653_15_gram597_left_eq box36653_15_gram597_right_eq box36653_15_gram598_checked box36653_15_gram643_checked

def box36653_15_gram674 : Tree 11 := .split 0 0x0 0 5 (176538294099918) box36653_15_gram675 box36653_15_gram702
private theorem box36653_15_gram674_checked : box36653_15_gram674.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram673_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram674_run box36653_15_gram674_left_eq box36653_15_gram674_right_eq box36653_15_gram675_checked box36653_15_gram702_checked

def box36653_15_gram673 : Tree 11 := .split 0 0x0 5 8 (-53751889668118) box36653_15_gram674 box36653_15_gram721
private theorem box36653_15_gram673_checked : box36653_15_gram673.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram672_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram673_run box36653_15_gram673_left_eq box36653_15_gram673_right_eq box36653_15_gram674_checked box36653_15_gram721_checked

def box36653_15_gram672 : Tree 11 := .split 1 0x4051 0 8 (151981013213558) box36653_15_gram673 box36653_15_gram760
private theorem box36653_15_gram672_checked : box36653_15_gram672.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram596_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram672_run box36653_15_gram672_left_eq box36653_15_gram672_right_eq box36653_15_gram673_checked box36653_15_gram760_checked

def box36653_15_gram596 : Tree 11 := .split 0 0x0 0 5 (151981013213558) box36653_15_gram597 box36653_15_gram672
private theorem box36653_15_gram596_checked : box36653_15_gram596.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram534_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram596_run box36653_15_gram596_left_eq box36653_15_gram596_right_eq box36653_15_gram597_checked box36653_15_gram672_checked

def box36653_15_gram534 : Tree 11 := .split 0 0x0 5 8 (-102866451440838) box36653_15_gram535 box36653_15_gram596
private theorem box36653_15_gram534_checked : box36653_15_gram534.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram194_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram534_run box36653_15_gram534_left_eq box36653_15_gram534_right_eq box36653_15_gram535_checked box36653_15_gram596_checked

def box36653_15_gram194 : Tree 11 := .split 1 0x4051 0 8 (102866451440838) box36653_15_gram195 box36653_15_gram534
private theorem box36653_15_gram194_checked : box36653_15_gram194.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram194_run box36653_15_gram194_left_eq box36653_15_gram194_right_eq box36653_15_gram195_checked box36653_15_gram534_checked

def box36653_15_gram0 : Tree 11 := .split 4 0x326074a9603254a1 0 5 (102866451440838) box36653_15_gram1 box36653_15_gram194
private theorem box36653_15_gram0_checked : box36653_15_gram0.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_start = true :=
  Tree.checkToFrom_split_eq box36653_15_gram0_run box36653_15_gram0_left_eq box36653_15_gram0_right_eq box36653_15_gram1_checked box36653_15_gram194_checked

def box36653_15 : CoherenceTree 11 := .box box36653_15_gram0

theorem box36653_15_checked : box36653_15.withAngles row36653Pattern row36653Orientation.signs row36653Cuts
    (fun _ _ => false) (200665709920282, 201095574986278) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36653Pattern) (s := row36653Orientation.signs) (cuts := row36653Cuts)
    (finish := (fun _ _ => false)) (b := (200665709920282, 201095574986278)) (t := box36653_15_gram0)
    box36653_15_start_eq box36653_15_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
