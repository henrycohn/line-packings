module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram145
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram151
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram161
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram166
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram171
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram176
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram183
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram188
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram191
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram201
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram208
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram216
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram227
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram234
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram265
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram282
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram285
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.box27679_12_gram298

/-! # Gram checks for row 27679 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27679_12_gram15 : Tree 12 := .split 0 0x0 1 7 (-62094916287866) box27679_12_gram16 box27679_12_gram37
private theorem box27679_12_gram15_checked : box27679_12_gram15.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram15_run box27679_12_gram15_left_eq box27679_12_gram15_right_eq box27679_12_gram16_checked box27679_12_gram37_checked

def box27679_12_gram1 : Tree 12 := .split 4 0x4395549364315431 1 7 (-97601671091274) box27679_12_gram2 box27679_12_gram15
private theorem box27679_12_gram1_checked : box27679_12_gram1.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram1_run box27679_12_gram1_left_eq box27679_12_gram1_right_eq box27679_12_gram2_checked box27679_12_gram15_checked

def box27679_12_gram89 : Tree 12 := .split 6 0xb490b084b083904380434031 1 7 (-106478359792126) box27679_12_gram90 box27679_12_gram97
private theorem box27679_12_gram89_checked : box27679_12_gram89.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram88_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram89_run box27679_12_gram89_left_eq box27679_12_gram89_right_eq box27679_12_gram90_checked box27679_12_gram97_checked

def box27679_12_gram104 : Tree 12 := .split 1 0xb384 1 7 (-106478359792126) box27679_12_gram105 box27679_12_gram116
private theorem box27679_12_gram104_checked : box27679_12_gram104.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram88_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram104_run box27679_12_gram104_left_eq box27679_12_gram104_right_eq box27679_12_gram105_checked box27679_12_gram116_checked

def box27679_12_gram88 : Tree 12 := .split 0 0x0 3 4 (155605910976610) box27679_12_gram89 box27679_12_gram104
private theorem box27679_12_gram88_checked : box27679_12_gram88.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram76_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram88_run box27679_12_gram88_left_eq box27679_12_gram88_right_eq box27679_12_gram89_checked box27679_12_gram104_checked

def box27679_12_gram76 : Tree 12 := .split 1 0xb384 1 7 (-115355048492978) box27679_12_gram77 box27679_12_gram88
private theorem box27679_12_gram76_checked : box27679_12_gram76.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram56_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram76_run box27679_12_gram76_left_eq box27679_12_gram76_right_eq box27679_12_gram77_checked box27679_12_gram88_checked

def box27679_12_gram56 : Tree 12 := .split 0 0x0 3 4 (145991029807753) box27679_12_gram57 box27679_12_gram76
private theorem box27679_12_gram56_checked : box27679_12_gram56.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram54_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram56_run box27679_12_gram56_left_eq box27679_12_gram56_right_eq box27679_12_gram57_checked box27679_12_gram76_checked

def box27679_12_gram54 : Tree 12 := .split 4 0xb083914380434031 1 7 (-133108425894682) box27679_12_gram55 box27679_12_gram56
private theorem box27679_12_gram54_checked : box27679_12_gram54.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram54_run box27679_12_gram54_left_eq box27679_12_gram54_right_eq box27679_12_gram55_checked box27679_12_gram56_checked

def box27679_12_gram53 : Tree 12 := .split 0 0x0 3 4 (165220792145467) box27679_12_gram54 box27679_12_gram127
private theorem box27679_12_gram53_checked : box27679_12_gram53.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram53_run box27679_12_gram53_left_eq box27679_12_gram53_right_eq box27679_12_gram54_checked box27679_12_gram127_checked

def box27679_12_gram141 : Tree 12 := .split 8 0xa3879143904375417341643154314031 1 7 (-88724982390422) box27679_12_gram142 box27679_12_gram145
private theorem box27679_12_gram141_checked : box27679_12_gram141.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram140_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram141_run box27679_12_gram141_left_eq box27679_12_gram141_right_eq box27679_12_gram142_checked box27679_12_gram145_checked

def box27679_12_gram160 : Tree 12 := .split 7 0xa89798718173b741974173417031 3 4 (141183589223324) box27679_12_gram161 box27679_12_gram166
private theorem box27679_12_gram160_checked : box27679_12_gram160.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram150_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram160_run box27679_12_gram160_left_eq box27679_12_gram160_right_eq box27679_12_gram161_checked box27679_12_gram166_checked

def box27679_12_gram150 : Tree 12 := .split 3 0xb38491437341 1 7 (-88724982390422) box27679_12_gram151 box27679_12_gram160
private theorem box27679_12_gram150_checked : box27679_12_gram150.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram140_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram150_run box27679_12_gram150_left_eq box27679_12_gram150_right_eq box27679_12_gram151_checked box27679_12_gram160_checked

def box27679_12_gram140 : Tree 12 := .split 0 0x0 3 4 (136376148638896) box27679_12_gram141 box27679_12_gram150
private theorem box27679_12_gram140_checked : box27679_12_gram140.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram139_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram140_run box27679_12_gram140_left_eq box27679_12_gram140_right_eq box27679_12_gram141_checked box27679_12_gram150_checked

def box27679_12_gram170 : Tree 12 := .split 6 0xb19398439143904364314031 1 7 (-70971604988718) box27679_12_gram171 box27679_12_gram176
private theorem box27679_12_gram170_checked : box27679_12_gram170.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram169_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram170_run box27679_12_gram170_left_eq box27679_12_gram170_right_eq box27679_12_gram171_checked box27679_12_gram176_checked

def box27679_12_gram182 : Tree 12 := .split 2 0x97417031 3 4 (141183589223324) box27679_12_gram183 box27679_12_gram188
private theorem box27679_12_gram182_checked : box27679_12_gram182.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram181_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram182_run box27679_12_gram182_left_eq box27679_12_gram182_right_eq box27679_12_gram183_checked box27679_12_gram188_checked

def box27679_12_gram181 : Tree 12 := .split 4 0xb193914380437341 1 7 (-70971604988718) box27679_12_gram182 box27679_12_gram191
private theorem box27679_12_gram181_checked : box27679_12_gram181.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram169_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram181_run box27679_12_gram181_left_eq box27679_12_gram181_right_eq box27679_12_gram182_checked box27679_12_gram191_checked

def box27679_12_gram169 : Tree 12 := .split 3 0xa8b7b781b741 3 4 (136376148638896) box27679_12_gram170 box27679_12_gram181
private theorem box27679_12_gram169_checked : box27679_12_gram169.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram139_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram169_run box27679_12_gram169_left_eq box27679_12_gram169_right_eq box27679_12_gram170_checked box27679_12_gram181_checked

def box27679_12_gram139 : Tree 12 := .split 3 0xb19391435431 1 7 (-79848293689570) box27679_12_gram140 box27679_12_gram169
private theorem box27679_12_gram139_checked : box27679_12_gram139.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram138_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram139_run box27679_12_gram139_left_eq box27679_12_gram139_right_eq box27679_12_gram140_checked box27679_12_gram169_checked

def box27679_12_gram200 : Tree 12 := .split 1 0x7341 1 7 (-88724982390422) box27679_12_gram201 box27679_12_gram208
private theorem box27679_12_gram200_checked : box27679_12_gram200.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram199_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram200_run box27679_12_gram200_left_eq box27679_12_gram200_right_eq box27679_12_gram201_checked box27679_12_gram208_checked

def box27679_12_gram215 : Tree 12 := .split 1 0x7341 1 7 (-88724982390422) box27679_12_gram216 box27679_12_gram227
private theorem box27679_12_gram215_checked : box27679_12_gram215.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram199_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram215_run box27679_12_gram215_left_eq box27679_12_gram215_right_eq box27679_12_gram216_checked box27679_12_gram227_checked

def box27679_12_gram199 : Tree 12 := .split 0 0x0 3 4 (155605910976610) box27679_12_gram200 box27679_12_gram215
private theorem box27679_12_gram199_checked : box27679_12_gram199.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram198_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram199_run box27679_12_gram199_left_eq box27679_12_gram199_right_eq box27679_12_gram200_checked box27679_12_gram215_checked

def box27679_12_gram198 : Tree 12 := .split 3 0xb384b1939143 1 7 (-79848293689570) box27679_12_gram199 box27679_12_gram234
private theorem box27679_12_gram198_checked : box27679_12_gram198.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram138_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram198_run box27679_12_gram198_left_eq box27679_12_gram198_right_eq box27679_12_gram199_checked box27679_12_gram234_checked

def box27679_12_gram138 : Tree 12 := .split 0 0x0 3 4 (145991029807753) box27679_12_gram139 box27679_12_gram198
private theorem box27679_12_gram138_checked : box27679_12_gram138.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram137_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram138_run box27679_12_gram138_left_eq box27679_12_gram138_right_eq box27679_12_gram139_checked box27679_12_gram198_checked

def box27679_12_gram264 : Tree 12 := .split 4 0x5493914390434031 1 7 (-44341538886162) box27679_12_gram265 box27679_12_gram282
private theorem box27679_12_gram264_checked : box27679_12_gram264.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram263_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram264_run box27679_12_gram264_left_eq box27679_12_gram264_right_eq box27679_12_gram265_checked box27679_12_gram282_checked

def box27679_12_gram263 : Tree 12 := .split 4 0xa187a8b7b781b741 3 4 (145991029807753) box27679_12_gram264 box27679_12_gram285
private theorem box27679_12_gram263_checked : box27679_12_gram263.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram137_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram263_run box27679_12_gram263_left_eq box27679_12_gram263_right_eq box27679_12_gram264_checked box27679_12_gram285_checked

def box27679_12_gram137 : Tree 12 := .split 4 0xb193914091434031 1 7 (-62094916287866) box27679_12_gram138 box27679_12_gram263
private theorem box27679_12_gram137_checked : box27679_12_gram137.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram136_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram137_run box27679_12_gram137_left_eq box27679_12_gram137_right_eq box27679_12_gram138_checked box27679_12_gram263_checked

def box27679_12_gram136 : Tree 12 := .split 0 0x0 3 4 (165220792145467) box27679_12_gram137 box27679_12_gram298
private theorem box27679_12_gram136_checked : box27679_12_gram136.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram136_run box27679_12_gram136_left_eq box27679_12_gram136_right_eq box27679_12_gram137_checked box27679_12_gram298_checked

def box27679_12_gram52 : Tree 12 := .split 1 0xb384 1 7 (-97601671091274) box27679_12_gram53 box27679_12_gram136
private theorem box27679_12_gram52_checked : box27679_12_gram52.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram52_run box27679_12_gram52_left_eq box27679_12_gram52_right_eq box27679_12_gram53_checked box27679_12_gram136_checked

def box27679_12_gram0 : Tree 12 := .split 11 0x32102130321021303210a8b4b1847563716376538531 3 4 (126761267470040) box27679_12_gram1 box27679_12_gram52
private theorem box27679_12_gram0_checked : box27679_12_gram0.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_start = true :=
  Tree.checkToFrom_split_eq box27679_12_gram0_run box27679_12_gram0_left_eq box27679_12_gram0_right_eq box27679_12_gram1_checked box27679_12_gram52_checked

def box27679_12 : CoherenceTree 12 := .box box27679_12_gram0

theorem box27679_12_checked : box27679_12.withAngles row27679Pattern row27679Orientation.signs row27679Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27679Pattern) (s := row27679Orientation.signs) (cuts := row27679Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27679_12_gram0)
    box27679_12_start_eq box27679_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
