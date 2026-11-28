module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram120
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram130
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram139
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram148
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram151
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram160
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram167
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram171
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram174
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram178
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram181
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram191
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram194
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram198
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram203
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram207
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.box21110_15_gram214

/-! # Gram checks for row 21110 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21110_15_gram24 : Tree 12 := .split 110 0xb083b3a2b1a2b261a254a154b1a2b261a690a490a640a140a254a154a054b1a2b2618043b1a281328271b261a4909076b4a5a254a154a054b583b3a2b1a2853281328271b261a4909640a1409076a354a254a154a054b1a281328271b2617621a490964061409076a254a154a054b1a2605281328271b261a4909640a1409076a254a154a0546543b1a27621a49096406340a1406140b2a69076b184a254a154a0546052a690a490a64096409076a054845365437621a4909640634061409076a05460528532a49096409076a05465437621a4909640634061407120 1 2 (77053228391073) box21110_15_gram25 box21110_15_gram26
private theorem box21110_15_gram24_checked : box21110_15_gram24.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram24_run box21110_15_gram24_left_eq box21110_15_gram24_right_eq box21110_15_gram25_checked box21110_15_gram26_checked

def box21110_15_gram18 : Tree 12 := .split 37 0x90769640a0546052a490907665437621964063406140907660527621a350964065436052a251a051634061405410a1549054957365436542a45154314231732153215021712042103210 0 7 (154979795003262) box21110_15_gram19 box21110_15_gram24
private theorem box21110_15_gram18_checked : box21110_15_gram18.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram18_run box21110_15_gram18_left_eq box21110_15_gram18_right_eq box21110_15_gram19_checked box21110_15_gram24_checked

def box21110_15_gram33 : Tree 12 := .split 23 0x8540a394a4958453953285328271a2519540a1549273807381328271543182314231732153215021712042103210 0 7 (154979795003262) box21110_15_gram34 box21110_15_gram37
private theorem box21110_15_gram33_checked : box21110_15_gram33.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram33_run box21110_15_gram33_left_eq box21110_15_gram33_right_eq box21110_15_gram34_checked box21110_15_gram37_checked

def box21110_15_gram17 : Tree 12 := .split 0 0x0 1 2 (80769722226788) box21110_15_gram18 box21110_15_gram33
private theorem box21110_15_gram17_checked : box21110_15_gram17.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram17_run box21110_15_gram17_left_eq box21110_15_gram17_right_eq box21110_15_gram18_checked box21110_15_gram33_checked

def box21110_15_gram43 : Tree 12 := .split 17 0xa35065436052a251a05163405410a154654363526052654254315321502142103210 0 7 (164928715484385) box21110_15_gram44 box21110_15_gram51
private theorem box21110_15_gram43_checked : box21110_15_gram43.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram43_run box21110_15_gram43_left_eq box21110_15_gram43_right_eq box21110_15_gram44_checked box21110_15_gram51_checked

def box21110_15_gram55 : Tree 12 := .split 30 0xa05481328271a49096409076a0546072813282717621a490964061409076a0546072813282717621a49096406140907696409076a054607276217120 1 2 (84486216062503) box21110_15_gram56 box21110_15_gram61
private theorem box21110_15_gram55_checked : box21110_15_gram55.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram55_run box21110_15_gram55_left_eq box21110_15_gram55_right_eq box21110_15_gram56_checked box21110_15_gram61_checked

def box21110_15_gram54 : Tree 12 := .split 29 0xa394a4909076762196406140907660529642a251a051762165216140a154a054927360526542a451543142317321532150219640712042103210 0 7 (164928715484385) box21110_15_gram55 box21110_15_gram62
private theorem box21110_15_gram54_checked : box21110_15_gram54.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram42_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram54_run box21110_15_gram54_left_eq box21110_15_gram54_right_eq box21110_15_gram55_checked box21110_15_gram62_checked

def box21110_15_gram42 : Tree 12 := .split 2 0x65436340 1 2 (80769722226788) box21110_15_gram43 box21110_15_gram54
private theorem box21110_15_gram42_checked : box21110_15_gram42.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram42_run box21110_15_gram42_left_eq box21110_15_gram42_right_eq box21110_15_gram43_checked box21110_15_gram54_checked

def box21110_15_gram16 : Tree 12 := .split 8 0x90419132927392537321532171203210 0 7 (159954255243824) box21110_15_gram17 box21110_15_gram42
private theorem box21110_15_gram16_checked : box21110_15_gram16.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram16_run box21110_15_gram16_left_eq box21110_15_gram16_right_eq box21110_15_gram17_checked box21110_15_gram42_checked

def box21110_15_gram14 : Tree 12 := .split 0 0x0 1 2 (73336734555358) box21110_15_gram15 box21110_15_gram16
private theorem box21110_15_gram14_checked : box21110_15_gram14.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram14_run box21110_15_gram14_left_eq box21110_15_gram14_right_eq box21110_15_gram15_checked box21110_15_gram16_checked

def box21110_15_gram6 : Tree 12 := .split 2 0x54105021 0 7 (150005334762701) box21110_15_gram7 box21110_15_gram14
private theorem box21110_15_gram6_checked : box21110_15_gram6.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram6_run box21110_15_gram6_left_eq box21110_15_gram6_right_eq box21110_15_gram7_checked box21110_15_gram14_checked

def box21110_15_gram74 : Tree 12 := .split 18 0x904281328271845385328132827154108132827182314231732153215021712042103210 0 7 (159954255243824) box21110_15_gram75 box21110_15_gram78
private theorem box21110_15_gram74_checked : box21110_15_gram74.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram73_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram74_run box21110_15_gram74_left_eq box21110_15_gram74_right_eq box21110_15_gram75_checked box21110_15_gram78_checked

def box21110_15_gram73 : Tree 12 := .split 4 0x6140607265407621 1 2 (98152901343007) box21110_15_gram74 box21110_15_gram83
private theorem box21110_15_gram73_checked : box21110_15_gram73.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram73_run box21110_15_gram73_left_eq box21110_15_gram73_right_eq box21110_15_gram74_checked box21110_15_gram83_checked

def box21110_15_gram69 : Tree 12 := .split 17 0x90418231213054104210321091327132927392537321502121307120321021303210 0 7 (150005334762701) box21110_15_gram70 box21110_15_gram73
private theorem box21110_15_gram69_checked : box21110_15_gram69.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram69_run box21110_15_gram69_left_eq box21110_15_gram69_right_eq box21110_15_gram70_checked box21110_15_gram73_checked

def box21110_15_gram5 : Tree 12 := .split 0 0x0 1 2 (88202709898219) box21110_15_gram6 box21110_15_gram69
private theorem box21110_15_gram5_checked : box21110_15_gram5.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram5_run box21110_15_gram5_left_eq box21110_15_gram5_right_eq box21110_15_gram6_checked box21110_15_gram69_checked

def box21110_15_gram89 : Tree 12 := .split 2 0x65436340 1 2 (80769722226788) box21110_15_gram90 box21110_15_gram97
private theorem box21110_15_gram89_checked : box21110_15_gram89.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram88_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram89_run box21110_15_gram89_left_eq box21110_15_gram89_right_eq box21110_15_gram90_checked box21110_15_gram97_checked

def box21110_15_gram104 : Tree 12 := .split 3 0x845365436340 1 2 (80769722226788) box21110_15_gram105 box21110_15_gram112
private theorem box21110_15_gram104_checked : box21110_15_gram104.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram88_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram104_run box21110_15_gram104_left_eq box21110_15_gram104_right_eq box21110_15_gram105_checked box21110_15_gram112_checked

def box21110_15_gram88 : Tree 12 := .split 5 0x54108571532150217120 0 7 (179852096206070) box21110_15_gram89 box21110_15_gram104
private theorem box21110_15_gram88_checked : box21110_15_gram88.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram86_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram88_run box21110_15_gram88_left_eq box21110_15_gram88_right_eq box21110_15_gram89_checked box21110_15_gram104_checked

def box21110_15_gram86 : Tree 12 := .split 0 0x0 1 2 (73336734555358) box21110_15_gram87 box21110_15_gram88
private theorem box21110_15_gram86_checked : box21110_15_gram86.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram85_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram86_run box21110_15_gram86_left_eq box21110_15_gram86_right_eq box21110_15_gram87_checked box21110_15_gram88_checked

def box21110_15_gram122 : Tree 12 := .split 3 0x845365436340 1 2 (80769722226788) box21110_15_gram123 box21110_15_gram130
private theorem box21110_15_gram122_checked : box21110_15_gram122.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram121_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram122_run box21110_15_gram122_left_eq box21110_15_gram122_right_eq box21110_15_gram123_checked box21110_15_gram130_checked

def box21110_15_gram138 : Tree 12 := .split 18 0xb486a3828671a851a25176216140a1546052853281328271543153215021712042103210 0 7 (204724397408877) box21110_15_gram139 box21110_15_gram142
private theorem box21110_15_gram138_checked : box21110_15_gram138.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram137_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram138_run box21110_15_gram138_left_eq box21110_15_gram138_right_eq box21110_15_gram139_checked box21110_15_gram142_checked

def box21110_15_gram147 : Tree 12 := .split 19 0x6140b48660528671762165216140605265428432813282715431423153215021712042103210 0 7 (204724397408877) box21110_15_gram148 box21110_15_gram151
private theorem box21110_15_gram147_checked : box21110_15_gram147.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram137_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram147_run box21110_15_gram147_left_eq box21110_15_gram147_right_eq box21110_15_gram148_checked box21110_15_gram151_checked

def box21110_15_gram137 : Tree 12 := .split 3 0x845365436340 1 2 (80769722226788) box21110_15_gram138 box21110_15_gram147
private theorem box21110_15_gram137_checked : box21110_15_gram137.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram121_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram137_run box21110_15_gram137_left_eq box21110_15_gram137_right_eq box21110_15_gram138_checked box21110_15_gram147_checked

def box21110_15_gram121 : Tree 12 := .split 4 0x5410852153215021 0 7 (199749937168316) box21110_15_gram122 box21110_15_gram137
private theorem box21110_15_gram121_checked : box21110_15_gram121.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram119_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram121_run box21110_15_gram121_left_eq box21110_15_gram121_right_eq box21110_15_gram122_checked box21110_15_gram137_checked

def box21110_15_gram119 : Tree 12 := .split 0 0x0 1 2 (73336734555358) box21110_15_gram120 box21110_15_gram121
private theorem box21110_15_gram119_checked : box21110_15_gram119.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram85_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram119_run box21110_15_gram119_left_eq box21110_15_gram119_right_eq box21110_15_gram120_checked box21110_15_gram121_checked

def box21110_15_gram85 : Tree 12 := .split 0 0x0 0 7 (189801016687193) box21110_15_gram86 box21110_15_gram119
private theorem box21110_15_gram85_checked : box21110_15_gram85.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram84_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram85_run box21110_15_gram85_left_eq box21110_15_gram85_right_eq box21110_15_gram86_checked box21110_15_gram119_checked

def box21110_15_gram159 : Tree 12 := .split 39 0x90769640907696409076964090769640907696409076964090769640907696409076964090766052a051762165219640614065436052652163406140a15490549573605275326521732161407120 1 2 (93177805620613) box21110_15_gram160 box21110_15_gram167
private theorem box21110_15_gram159_checked : box21110_15_gram159.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram158_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram159_run box21110_15_gram159_left_eq box21110_15_gram159_right_eq box21110_15_gram160_checked box21110_15_gram167_checked

def box21110_15_gram170 : Tree 12 := .split 6 0x6140a1546052652161407320 1 2 (93177805620613) box21110_15_gram171 box21110_15_gram174
private theorem box21110_15_gram170_checked : box21110_15_gram170.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram158_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram170_run box21110_15_gram170_left_eq box21110_15_gram170_right_eq box21110_15_gram171_checked box21110_15_gram174_checked

def box21110_15_gram158 : Tree 12 := .split 11 0x90419132654054109273925373215321502171203210 0 7 (179852096206070) box21110_15_gram159 box21110_15_gram170
private theorem box21110_15_gram158_checked : box21110_15_gram158.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram157_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram158_run box21110_15_gram158_left_eq box21110_15_gram158_right_eq box21110_15_gram159_checked box21110_15_gram170_checked

def box21110_15_gram177 : Tree 12 := .split 47 0xb0636052813282714231652173215321502163406140213071205410421032106052652150216140213032106052a05190416521614021303210a15460526542913250216540213054104210321092739253732150212130732071203210 0 7 (179852096206070) box21110_15_gram178 box21110_15_gram181
private theorem box21110_15_gram177_checked : box21110_15_gram177.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram157_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram177_run box21110_15_gram177_left_eq box21110_15_gram177_right_eq box21110_15_gram178_checked box21110_15_gram181_checked

def box21110_15_gram157 : Tree 12 := .split 0 0x0 1 2 (98152901343007) box21110_15_gram158 box21110_15_gram177
private theorem box21110_15_gram157_checked : box21110_15_gram157.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram156_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram157_run box21110_15_gram157_left_eq box21110_15_gram157_right_eq box21110_15_gram158_checked box21110_15_gram177_checked

def box21110_15_gram190 : Tree 12 := .split 6 0x6140a1546052652161406052 1 2 (93177805620613) box21110_15_gram191 box21110_15_gram194
private theorem box21110_15_gram190_checked : box21110_15_gram190.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram189_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram190_run box21110_15_gram190_left_eq box21110_15_gram190_right_eq box21110_15_gram191_checked box21110_15_gram194_checked

def box21110_15_gram197 : Tree 12 := .split 0 0x0 1 2 (93177805620613) box21110_15_gram198 box21110_15_gram203
private theorem box21110_15_gram197_checked : box21110_15_gram197.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram189_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram197_run box21110_15_gram197_left_eq box21110_15_gram197_right_eq box21110_15_gram198_checked box21110_15_gram203_checked

def box21110_15_gram189 : Tree 12 := .split 3 0x654054105021 0 7 (199749937168316) box21110_15_gram190 box21110_15_gram197
private theorem box21110_15_gram189_checked : box21110_15_gram189.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram188_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram189_run box21110_15_gram189_left_eq box21110_15_gram189_right_eq box21110_15_gram190_checked box21110_15_gram197_checked

def box21110_15_gram206 : Tree 12 := .split 26 0x60524231652161402130421032106052a051652153215021614021303210a1546052654265402130541042103210502121303210 0 7 (199749937168316) box21110_15_gram207 box21110_15_gram214
private theorem box21110_15_gram206_checked : box21110_15_gram206.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram188_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram206_run box21110_15_gram206_left_eq box21110_15_gram206_right_eq box21110_15_gram207_checked box21110_15_gram214_checked

def box21110_15_gram188 : Tree 12 := .split 1 0x7320 1 2 (98152901343007) box21110_15_gram189 box21110_15_gram206
private theorem box21110_15_gram188_checked : box21110_15_gram188.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram156_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram188_run box21110_15_gram188_left_eq box21110_15_gram188_right_eq box21110_15_gram189_checked box21110_15_gram206_checked

def box21110_15_gram156 : Tree 12 := .split 4 0x8471213071203210 0 7 (189801016687193) box21110_15_gram157 box21110_15_gram188
private theorem box21110_15_gram156_checked : box21110_15_gram156.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram84_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram156_run box21110_15_gram156_left_eq box21110_15_gram156_right_eq box21110_15_gram157_checked box21110_15_gram188_checked

def box21110_15_gram84 : Tree 12 := .split 0 0x0 1 2 (88202709898219) box21110_15_gram85 box21110_15_gram156
private theorem box21110_15_gram84_checked : box21110_15_gram84.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram84_run box21110_15_gram84_left_eq box21110_15_gram84_right_eq box21110_15_gram85_checked box21110_15_gram156_checked

def box21110_15_gram4 : Tree 12 := .split 7 0x2130321021533210215321303210 0 7 (169903175724947) box21110_15_gram5 box21110_15_gram84
private theorem box21110_15_gram4_checked : box21110_15_gram4.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box21110_15_gram4_run box21110_15_gram4_left_eq box21110_15_gram4_right_eq box21110_15_gram5_checked box21110_15_gram84_checked

def box21110_15_gram0 : Tree 12 := .split 4 0x9043853154206310 0 7 (130107493800455) box21110_15_gram1 box21110_15_gram4
private theorem box21110_15_gram0_checked : box21110_15_gram0.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_start = true :=
  Tree.checkToFrom_split_eq box21110_15_gram0_run box21110_15_gram0_left_eq box21110_15_gram0_right_eq box21110_15_gram1_checked box21110_15_gram4_checked

def box21110_15 : CoherenceTree 12 := .box box21110_15_gram0

theorem box21110_15_checked : box21110_15.withAngles row21110Pattern row21110Orientation.signs row21110Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21110Pattern) (s := row21110Orientation.signs) (cuts := row21110Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box21110_15_gram0)
    box21110_15_start_eq box21110_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
