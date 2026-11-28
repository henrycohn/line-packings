module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Box15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Box14

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row25126Code : RotationCode := ⟨"12 bcd,adef,afghi,ajkb,bkl,bgc,cfJh,cgK,cKL,dLG,dHIe,eIJ",12,0x280400a05002040001040410401404145,[0x228404,0xd2bc0806,0x8c03,0x1c613,0x1aca14,0xb1b4ce16,0x450c24,0x14c9d9026,0x3d5234,0x137935636,0x31443,0x39843,0x855c44,0x2da53,0x35e53,0x7d2254,0x147b6465,0x1363aa75,0xb46884,0xac2e94]⟩

def row25126Orientation : OrientationData 12 := .signed 0x4d020800000600308000002040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006288b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122841000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,18,8,22,2⟩,⟨7,5,22,19,1⟩,⟨7,17,19,12,2⟩,⟨10,11,12,4,10⟩,⟨1,12,4,16,0⟩,⟨1,19,16,23,0⟩,⟨1,9,23,18,0⟩,⟨1,16,18,6,0⟩,⟨18,15,20,17,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨17,8,7,21,3⟩,⟨9,13,11,13,3⟩,⟨16,14,13,15,5⟩]

def row25126Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 1⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 2⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 3⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 4⟩,
    .sector ⟨4, [10, 12, 14, 16, 0], 3⟩,
    .sector ⟨4, [12, 14, 16, 0, 10], 2⟩,
    .sector ⟨6, [0, 18, 20, 2], 2⟩,
    .sector ⟨8, [2, 20, 22], 1⟩,
    .sector ⟨10, [2, 12, 4], 1⟩,
    .sector ⟨14, [12, 21, 4], 1⟩,
    .sector ⟨20, [6, 15, 17, 8], 1⟩,
    .sector ⟨20, [6, 15, 17, 8], 2⟩,
    .sector ⟨20, [15, 17, 8, 6], 1⟩,
    .sector ⟨20, [15, 17, 8, 6], 2⟩,
    .fan ⟨12,14,4,10⟩]

def tree25126 : CoherenceTree 12 := .split (206743370393976) (.box (.close 23 0xa053a5315031a570a16053a7a58673856185a574a5836082735261528032a6705470816021608130213083203210)) (.box (.close 7 0x53a7a5877385a583875373528320))

set_option maxHeartbeats 2000000 in
theorem tree25126_checked : tree25126.withAngles (PackedGram.pattern row25126Code.edges)
    (row25126Orientation : OrientationData 12).signs row25126Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case25126 : FaceCase 12 Order12.bounds tab12 where
  index := 25126
  code := row25126Code
  orientation := row25126Orientation
  cuts := row25126Cuts
  tree := tree25126
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree25126_checked

def row25128Code : RotationCode := ⟨"12 bcd,adef,afghi,ajkb,bkl,bgc,cfJh,cgKi,chL,dLG,dHe,eIJ",12,0x280400205002040401040410401404145,[0x228404,0xd2bc0806,0x8c03,0x1c613,0x1aca14,0xb1b4ce16,0x450c24,0x14c9d9026,0x3d5234,0x137935636,0x31443,0x39843,0x41c43,0x2da53,0x35e53,0x3e253,0x147b6465,0x1363aa75,0x168be885,0x15742e95]⟩

def row25128Orientation : OrientationData 12 := .signed 0x22fa4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000448a1c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000132680000000000000000000000000000000000000000000066812000000000000000000000000000000000000000000000000000000000000020e2340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d020800000000000000002040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006288b44a62000000000000000000000000000000000000000000000000000000000000000000000000148120000000000000000000000122841000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,18,8,22,2⟩,⟨7,5,22,19,1⟩,⟨7,17,19,12,2⟩,⟨10,11,12,4,10⟩,⟨1,12,4,16,0⟩,⟨1,19,16,23,0⟩,⟨1,9,23,18,0⟩,⟨1,16,18,6,0⟩,⟨18,15,15,17,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨17,8,7,21,3⟩,⟨9,13,11,13,3⟩,⟨16,14,13,15,5⟩]

def row25128Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 1⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 2⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 3⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 4⟩,
    .sector ⟨4, [10, 12, 14, 16, 0], 3⟩,
    .sector ⟨6, [0, 18, 20, 2], 2⟩,
    .sector ⟨6, [18, 20, 2, 0], 2⟩,
    .sector ⟨8, [2, 20, 22], 1⟩,
    .sector ⟨10, [2, 12, 4], 1⟩,
    .sector ⟨14, [4, 12, 21, 16], 2⟩,
    .sector ⟨14, [12, 21, 16, 4], 1⟩,
    .sector ⟨14, [21, 16, 4, 12], 1⟩,
    .sector ⟨20, [15, 8, 6], 1⟩,
    .sector ⟨22, [8, 17, 19], 2⟩,
    .fan ⟨12,14,4,10⟩,
    .fan ⟨14,16,4,12⟩]

def tree25128 : CoherenceTree 12 := .split (206743370393976) (.box (.close 29 0xa052a051a541a160a5876185a275507450a3a053a5415470a860a16081608120a5876185a572a86285628152615274a0a6708160216021303210)) (.box (.split 12 0x816061858120a587a572856261526491816021602130a820 6 10 (-147118320747278) (.close 2 0xa065a670) (.split 19 0x8162a5415470a16061852165a0538162a58761852165816274a0a86074606185216564a0a670 8 10 (-161478428206497) (.close 11 0xa07550a3a05370828032a541a160a687a58783a5a875) (.close 12 0x50a7a58670a5a875a07550a2a541a287a586a186a685a875))))

set_option maxHeartbeats 2000000 in
theorem tree25128_checked : tree25128.withAngles (PackedGram.pattern row25128Code.edges)
    (row25128Orientation : OrientationData 12).signs row25128Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case25128 : FaceCase 12 Order12.bounds tab12 where
  index := 25128
  code := row25128Code
  orientation := row25128Orientation
  cuts := row25128Cuts
  tree := tree25128
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree25128_checked

def row25183Code : RotationCode := ⟨"12 bcd,adef,afghi,ajkeb,bdH,blc,cKh,cgEi,chj,diL,dLG,fJK",12,0xa01000081010040401048400401444145,[0x228404,0x6940805,0x8c03,0x1c613,0x1aca14,0x58cce15,0x20c23,0x2ad38bd027,0x1d233,0x25d095d637,0xcad9445,0x39843,0x41c43,0xbbd1a55,0x35e53,0x3e253,0xa5e464,0x87b6865,0x15639275,0x9daa74]⟩

def row25183Orientation : OrientationData 12 := .signed 0x6717a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022f4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,17,8,15,2⟩,⟨7,15,15,17,2⟩,⟨7,5,17,19,1⟩,⟨7,19,19,22,2⟩,⟨10,18,21,12,4⟩,⟨10,11,12,4,10⟩,⟨1,12,4,16,0⟩,⟨1,9,16,18,0⟩,⟨1,16,18,6,0⟩,⟨17,13,20,13,5⟩,⟨17,14,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨18,8,7,9,3⟩]

def row25183Cuts : List (AngleCut 12) := [.sector ⟨4, [0, 10, 12, 14, 16], 3⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 4⟩,
    .sector ⟨6, [0, 18, 20, 8, 2], 1⟩,
    .sector ⟨6, [18, 20, 8, 2, 0], 2⟩,
    .sector ⟨14, [4, 12, 9, 16], 2⟩,
    .sector ⟨14, [9, 16, 4, 12], 1⟩,
    .sector ⟨16, [14, 18, 4], 1⟩,
    .fan ⟨6,8,2,0⟩]

def tree25183 : CoherenceTree 12 := .box (.close 7 0x9487974094879740948797408420)

set_option maxHeartbeats 2000000 in
theorem tree25183_checked : tree25183.withAngles (PackedGram.pattern row25183Code.edges)
    (row25183Orientation : OrientationData 12).signs row25183Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case25183 : FaceCase 12 Order12.bounds tab12 where
  index := 25183
  code := row25183Code
  orientation := row25183Orientation
  cuts := row25183Cuts
  tree := tree25183
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree25183_checked

def row25185Code : RotationCode := ⟨"12 bcd,adef,afghi,ajkeb,bdH,blc,clK,cKEi,chj,diL,dGH,fJg",12,0x205000281010040401008400401444145,[0x228404,0x6940805,0x8c03,0x1c613,0x1aca14,0x58cce15,0x20c23,0x2ad38bd027,0x1d233,0x25d095d637,0x659444,0x755844,0x41c43,0x5dda54,0x6d1e54,0x3e253,0x146de465,0x43e864,0xab9274,0x13b32a75]⟩

def row25185Orientation : OrientationData 12 := .signed 0x6717a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022f4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,17,8,15,2⟩,⟨7,15,15,17,2⟩,⟨7,5,17,19,1⟩,⟨7,19,19,22,2⟩,⟨10,11,12,4,10⟩,⟨1,12,4,16,0⟩,⟨1,9,16,18,0⟩,⟨1,16,18,6,0⟩,⟨17,14,20,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨19,18,7,21,9⟩,⟨9,13,11,23,3⟩,⟨9,8,9,3,7⟩]

def row25185Cuts : List (AngleCut 12) := [.sector ⟨4, [0, 10, 12, 14, 16], 3⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 4⟩,
    .sector ⟨6, [0, 18, 20, 8, 2], 1⟩,
    .sector ⟨6, [18, 20, 8, 2, 0], 2⟩,
    .sector ⟨14, [4, 21, 9, 16], 2⟩,
    .sector ⟨14, [9, 16, 4, 21], 1⟩,
    .sector ⟨16, [14, 18, 4], 1⟩,
    .fan ⟨6,8,2,0⟩]

def tree25185 : CoherenceTree 12 := .box (.close 7 0x9487974094879740948797408420)

set_option maxHeartbeats 2000000 in
theorem tree25185_checked : tree25185.withAngles (PackedGram.pattern row25185Code.edges)
    (row25185Orientation : OrientationData 12).signs row25185Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case25185 : FaceCase 12 Order12.bounds tab12 where
  index := 25185
  code := row25185Code
  orientation := row25185Orientation
  cuts := row25185Cuts
  tree := tree25185
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree25185_checked

def tree25292 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box25292_0) (box25292_1)) (.split (204896190859312) (box25292_2) (box25292_3))) (.split (206004498580110) (.split (205635062673177) (box25292_4) (box25292_5)) (.split (206373934487043) (box25292_6) (box25292_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box25292_8) (box25292_9)) (.split (207851678114774) (box25292_10) (box25292_11))) (.split (208959985835573) (.split (208590549928640) (box25292_12) (box25292_13)) (.split (209329421742506) (box25292_14) (box25292_15))))

theorem tree25292_checked : tree25292.withAngles row25292Pattern row25292Orientation.signs row25292Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box25292_0_checked box25292_1_checked) (CoherenceTree.withAngles_split_of box25292_2_checked box25292_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box25292_4_checked box25292_5_checked) (CoherenceTree.withAngles_split_of box25292_6_checked box25292_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box25292_8_checked box25292_9_checked) (CoherenceTree.withAngles_split_of box25292_10_checked box25292_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box25292_12_checked box25292_13_checked) (CoherenceTree.withAngles_split_of box25292_14_checked box25292_15_checked))))

def case25292 : FaceCase 12 Order12.bounds tab12 where
  index := 25292
  code := ⟨"12 bcd,adef,agh,ahieb,bdGj,bjk,cIE,cld,dKG,eLf,fLI,hJK",12,0xa10000810000500204001408400444145,[0x1191a28407,0x338804,0x8c03,0x1c613,0xd75834a17,0x2bce14,0x20c23,0x549024,0x1d233,0x4cd634,0x1d69a5846,0x1a895de56,0x10ad9c65,0x436064,0x8b1274,0xfbd2275,0xa5e4a4,0x9daab4]⟩
  orientation := row25292Orientation
  cuts := row25292Cuts
  tree := tree25292
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree25292_checked

def row25293Code : RotationCode := ⟨"12 bcd,adef,agh,ahieb,bdGj,bjk,cIEJ,cld,dKG,eGLf,fLI,hJK",12,0xa10000810002500204001408400444145,[0x1191a28407,0x338804,0x8c03,0x1c613,0xd75834a17,0x2bce14,0x20c23,0x549024,0x1d233,0x4cd634,0xeb4d845,0xd95de55,0x10ad9c65,0x436064,0x8b1274,0xfbd2275,0x49a83,0x32693,0xa5e4a4,0x9daab4]⟩

def row25293Orientation : OrientationData 12 := .signed 0x838cd0000000000000000000000000000000000000000000000000000000000000000000000000000051033800000000000000000000000000000000000000220204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001019c200000071002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c00000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,20,0⟩,⟨0,15,20,17,0⟩,⟨0,14,17,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,18,2⟩,⟨18,11,18,23,5⟩,⟨15,5,15,7,1⟩,⟨14,8,7,9,3⟩,⟨14,17,9,12,7⟩,⟨10,19,19,22,4⟩,⟨10,12,22,14,4⟩,⟨6,13,6,8,2⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩,⟨8,9,3,9,7⟩]

def row25293Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨12, [4, 17, 9, 19], 1⟩,
    .sector ⟨12, [4, 17, 9, 19], 2⟩,
    .fan ⟨6,8,2,0⟩]

def tree25293 : CoherenceTree 12 := .box (.split 1 0x8240 0 7 (187724690823300) (.close 35 0x87408720842074207483708280728042704282714280718084708740824087208420742074838073708282718240213087208073874082408720807332708240872080737042) (.close 2 0x70424270))

set_option maxHeartbeats 2000000 in
theorem tree25293_checked : tree25293.withAngles (PackedGram.pattern row25293Code.edges)
    (row25293Orientation : OrientationData 12).signs row25293Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case25293 : FaceCase 12 Order12.bounds tab12 where
  index := 25293
  code := row25293Code
  orientation := row25293Orientation
  cuts := row25293Cuts
  tree := tree25293
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree25293_checked

def row25295Code : RotationCode := ⟨"12 bcd,adef,agh,ahieb,bdGj,bjk,cIEl,clKd,dKG,eLf,fHI,gJh",12,0x214000a10000500204001408400444145,[0x1191a28407,0x338804,0x8c03,0x1c613,0xd75834a17,0x2bce14,0x20c23,0x549024,0x1d233,0x4cd634,0x759844,0x6dde54,0x855c64,0x436064,0x8b1274,0x7d2274,0x95da84,0x65a694,0x147de4a5,0x13b3aab5]⟩

def row25295Orientation : OrientationData 12 := .signed 0x123acb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000838cd00000000000000000000000000000000008c8841322100000000000000000000000000000000051033800000000000000000000000000000000000000220205888010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001019c200000071002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,20,0⟩,⟨0,15,20,17,0⟩,⟨0,14,17,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,18,2⟩,⟨18,11,23,15,5⟩,⟨15,5,15,7,1⟩,⟨14,8,7,9,3⟩,⟨14,17,9,12,7⟩,⟨10,19,22,14,4⟩,⟨1,12,14,6,0⟩,⟨6,13,6,8,2⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩,⟨8,9,3,9,7⟩]

def row25295Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 6, 13, 18], 2⟩,
    .sector ⟨12, [4, 17, 9, 22], 1⟩,
    .sector ⟨12, [4, 17, 9, 22], 2⟩,
    .sector ⟨12, [17, 9, 22, 4], 2⟩,
    .sector ⟨14, [22, 21, 6, 4], 2⟩,
    .fan ⟨6,8,2,0⟩]

def tree25295 : CoherenceTree 12 := .box (.split 4 0xb287b183b1738240 0 7 (187724690823300) (.close 48 0x80728042704284718271872142808740824021308420742071203210218681b3748380737082b3818271b180218082408720218681b38073b0728271b18087408240213087203210b28781b38073b180218032708740824087208073b0727042) (.close 2 0x70424270))

set_option maxHeartbeats 2000000 in
theorem tree25295_checked : tree25295.withAngles (PackedGram.pattern row25295Code.edges)
    (row25295Orientation : OrientationData 12).signs row25295Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case25295 : FaceCase 12 Order12.bounds tab12 where
  index := 25295
  code := row25295Code
  orientation := row25295Orientation
  cuts := row25295Cuts
  tree := tree25295
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree25295_checked

def tree25296 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box25296_0) (.split (204896190859312) (box25296_1) (box25296_2))) (.split (206004498580110) (.split (205635062673177) (box25296_3) (box25296_4)) (.split (206373934487043) (box25296_5) (box25296_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box25296_7) (box25296_8)) (.split (207851678114774) (box25296_9) (box25296_10))) (.split (208959985835573) (.split (208590549928640) (box25296_11) (box25296_12)) (.split (209329421742506) (box25296_13) (box25296_14))))

theorem tree25296_checked : tree25296.withAngles row25296Pattern row25296Orientation.signs row25296Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box25296_0_checked (CoherenceTree.withAngles_split_of box25296_1_checked box25296_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box25296_3_checked box25296_4_checked) (CoherenceTree.withAngles_split_of box25296_5_checked box25296_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box25296_7_checked box25296_8_checked) (CoherenceTree.withAngles_split_of box25296_9_checked box25296_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box25296_11_checked box25296_12_checked) (CoherenceTree.withAngles_split_of box25296_13_checked box25296_14_checked))))

def case25296 : FaceCase 12 Order12.bounds tab12 where
  index := 25296
  code := ⟨"12 bcd,adef,agh,ahieb,bdGj,bjk,ckE,cld,dlK,eLf,fIg,hJi",12,0x250000850000500004001408400444145,[0x8ca28406,0x338804,0x8c03,0x1c613,0x6bab4a16,0x2bce14,0x20c23,0x549024,0x1d233,0x4cd634,0x1d69a5846,0x1a895de56,0x859c64,0x86d6065,0x11a31275,0x7de274,0x148de4a5,0x13b42ab5]⟩
  orientation := row25296Orientation
  cuts := row25296Cuts
  tree := tree25296
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree25296_checked

def row25297Code : RotationCode := ⟨"12 bcd,adef,agh,ahieb,bdGj,bjk,ckE,clid,dhlK,eLf,fIg,hJi",12,0x250000850000500404001408400444145,[0x8ca28406,0x338804,0x8c03,0x1c613,0x6bab4a16,0x2bce14,0x20c23,0x549024,0x1d233,0x4cd634,0x1d69a5846,0x1a895de56,0x41c63,0x86d6065,0x11a31275,0x3e273,0x148de4a5,0x13b42ab5,0x42ce3,0x5e2f3]⟩

def row25297Orientation : OrientationData 12 := .signed 0x2eaa4400000000000000000000000000000000000000000001bc9512d34ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001651410000000000000000000000000000000000000000000028a104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018a10400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,20,0⟩,⟨0,14,20,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,18,2⟩,⟨16,19,23,17,10⟩,⟨14,8,7,9,3⟩,⟨14,15,17,7,9⟩,⟨10,9,9,19,3⟩,⟨10,17,19,22,4⟩,⟨10,18,22,14,4⟩,⟨1,12,14,6,0⟩,⟨6,13,6,8,2⟩,⟨11,5,5,15,1⟩,⟨11,4,13,5,1⟩,⟨8,3,7,3,1⟩]

def row25297Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 6, 13, 18], 2⟩,
    .sector ⟨8, [6, 13, 18, 2], 2⟩,
    .sector ⟨10, [2, 18, 20], 2⟩,
    .sector ⟨18, [8, 23, 10], 1⟩,
    .sector ⟨18, [8, 23, 10], 2⟩,
    .sector ⟨18, [23, 10, 8], 1⟩,
    .sector ⟨20, [10, 17, 12], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨16,6,14,22⟩]

def tree25297 : CoherenceTree 12 := .box (.split 8 0xba81b187a165b483b083b173b0439043 5 11 (-145082533475282) (.close 4 0x95b353b993b5b593) (.close 20 0x40b99054b073b45354b0b480b54070b850b4b054b45354b1543050b3b05150b354b9b1a550b4b593))

set_option maxHeartbeats 2000000 in
theorem tree25297_checked : tree25297.withAngles (PackedGram.pattern row25297Code.edges)
    (row25297Orientation : OrientationData 12).signs row25297Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case25297 : FaceCase 12 Order12.bounds tab12 where
  index := 25297
  code := row25297Code
  orientation := row25297Orientation
  cuts := row25297Cuts
  tree := tree25297
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree25297_checked

def row25299Code : RotationCode := ⟨"12 bcd,adef,agh,ahieb,bdGj,bjk,ckEl,clid,dhK,eLf,fIg,gJh",12,0x214000850000500404001408400444145,[0x8ca28406,0x338804,0x8c03,0x1c613,0x6bab4a16,0x2bce14,0x20c23,0x549024,0x1d233,0x4cd634,0x759844,0x6dde54,0x41c63,0x86d6065,0x11a31275,0x3e273,0x95da84,0x65a694,0x2917de4a6,0x276742ab6]⟩

def row25299Orientation : OrientationData 12 := .signed 0x71002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100200000020801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,20,0⟩,⟨0,14,20,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,18,2⟩,⟨18,11,23,15,5⟩,⟨18,15,15,17,7⟩,⟨14,8,7,9,3⟩,⟨14,17,9,12,7⟩,⟨10,19,22,14,4⟩,⟨1,12,14,6,0⟩,⟨6,13,6,8,2⟩,⟨11,5,5,15,1⟩,⟨11,4,13,5,1⟩,⟨8,9,3,9,7⟩,⟨8,3,7,3,1⟩]

def row25299Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨12, [4, 20, 9, 22], 2⟩,
    .sector ⟨14, [4, 22, 16, 6], 2⟩,
    .sector ⟨14, [4, 22, 16, 6], 3⟩,
    .fan ⟨6,8,2,0⟩]

def tree25299 : CoherenceTree 12 := .split (206743370393976) (.box (.close 4 0x7120704242712180)) (.box (.close 4 0x3120324032412180))

set_option maxHeartbeats 2000000 in
theorem tree25299_checked : tree25299.withAngles (PackedGram.pattern row25299Code.edges)
    (row25299Orientation : OrientationData 12).signs row25299Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case25299 : FaceCase 12 Order12.bounds tab12 where
  index := 25299
  code := row25299Code
  orientation := row25299Orientation
  cuts := row25299Cuts
  tree := tree25299
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree25299_checked

def row25301Code : RotationCode := ⟨"12 bcd,adef,agh,ahieb,bdGj,bjk,ckIE,cld,dlKG,eLf,fIg,hJi",12,0x250000850000500204001408400444145,[0x8ca28406,0x338804,0x8c03,0x1c613,0x6bab4a16,0x2bce14,0x20c23,0x549024,0x1d233,0x4cd634,0x1d69a5846,0x1a895de56,0x859c64,0x436064,0x8b1274,0x7de274,0x148de4a5,0x13b42ab5,0x468c3,0x560d3]⟩

def row25301Orientation : OrientationData 12 := .signed 0x297944a46f10000000000000000000000000000000000000000000023794575a6b000001bc9512d34ac0000000000000000000001859cd00000000000000001342cd0000000000000000163acb0000004bacb2ce33523acb00000000000000000b258b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095231000000000002925440000000000000000000000000000000008d193000000000000000000000000000000000000000000000000000000000000000000000001651410000000000048ca0513281000000000000000000000028a1040000000000000000000000000000000000000000000000000000000a080100000000000000000000000000000000000000000000000000000005d34ac0000000000000000000000000000000000000000000000000000000000000000000000044a92000000000000000000000000000000000000000000000000000000000000000000000000000000838cd000000000000000000000010d838000000000000000000000000000000000000000000000000051033800000000000000000000000000000000000000000000000000000007258b0000007308b0000000000000000000000000000000000000000000052472c0000000000000000000001019c200000071002000000000000000000000018a104000000c86b8000000000000000000000000000000000000000000006080100000000000148120000000000000000000000000000000000000000000004184700000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,20,0⟩,⟨0,18,20,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,18,2⟩,⟨16,15,23,17,7⟩,⟨18,14,17,12,7⟩,⟨10,9,9,19,3⟩,⟨10,17,19,22,4⟩,⟨10,12,22,14,4⟩,⟨6,13,6,8,2⟩,⟨11,5,5,15,1⟩,⟨11,4,13,5,1⟩,⟨14,8,7,9,3⟩,⟨17,19,21,16,11⟩,⟨5,3,1,7,3⟩]

def row25301Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨4, [12, 14, 0], 1⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 6, 13, 18], 2⟩,
    .sector ⟨8, [6, 13, 18, 2], 2⟩,
    .sector ⟨8, [13, 18, 2, 6], 1⟩,
    .sector ⟨10, [2, 18, 20], 1⟩,
    .sector ⟨10, [2, 18, 20], 2⟩,
    .sector ⟨10, [18, 20, 2], 1⟩,
    .sector ⟨12, [4, 20, 17, 9], 2⟩,
    .sector ⟨12, [4, 20, 17, 9], 3⟩,
    .sector ⟨12, [20, 17, 9, 4], 2⟩,
    .sector ⟨14, [4, 22, 6], 1⟩,
    .sector ⟨14, [4, 22, 6], 2⟩,
    .sector ⟨16, [6, 22, 21, 13], 1⟩,
    .sector ⟨16, [6, 22, 21, 13], 2⟩,
    .sector ⟨16, [6, 22, 21, 13], 3⟩,
    .sector ⟨16, [22, 21, 13, 6], 1⟩,
    .sector ⟨16, [22, 21, 13, 6], 2⟩,
    .sector ⟨18, [8, 23, 10], 1⟩,
    .sector ⟨18, [8, 23, 10], 2⟩,
    .sector ⟨20, [10, 17, 12], 2⟩,
    .sector ⟨22, [14, 19, 16], 1⟩,
    .sector ⟨22, [19, 16, 14], 1⟩,
    .fan ⟨6,8,2,0⟩]

def tree25301 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.box (.close 40 0x754154a775b6b57665a374a3a751754175b9b5a9a7b85476a16597b46574ba8197617541a740a098a186b476b17696b498a4b16496a354a3a0839083a9539153a0439043a762637175317621b4802180)) (.box (.split 45 0x75b997a3a7b8ba98b195504198406394906450a1ba817541b5a954769176a16597b46574b174b082b072ba817541a740a186b476b276b17696b4b2746074b16454a3b483a953a0439043a76263718761a0617531762142802180 5 6 (124381213708852) (.split 1 0x65a3 5 11 (-97974579427463) (.close 17 0x54b754a7b47575a4b574a75474a3a4715471a75175b6a174a754547175b954b9b576) (.close 2 0xb54154b0)) (.close 2 0x765465a3)))) (.split (208221114021707) (.split (207482242207841) (.box (.close 49 0xa17575b4a174a75474a35471a75175b9a7b8ba98b576a16597b476b465a397617541984075b9b5a9b4765476917697b496b476b46394ba749674657497a37541a740a186b47696b4a76454a3a78374839083a953a0439043768163718761a0617531)) (.box (.close 53 0xa17575b475a4b574a174a75474a35471a7517541a74075b9a7b8b57665a39761ba4075b9b5a9b47654769176a16597b496b476b4ba7496746574b07497a37483b073b382327175412180a740a786a186b476a764b36454a38493a953a943a043768163718761a0617531))) (.box (.close 94 0xa354a4715471a751534154a771a5a17575b475a4b574a17454a374835471a74075b9a7b8a486b576976187617541ba40b54075b984b6b596a4865476917697b496b4b674967465746174b07454a374838143a043704350a1976187617541b04184b6a486b4769176a16597b496b476b4b67496746574b174a1746174a76454a374838143a043876197417541a74084b6a486b476917697b496b476b4b674814384b674b6b476b17676b4b184b6745493a783b483a043b382a0417531)))

set_option maxHeartbeats 2000000 in
theorem tree25301_checked : tree25301.withAngles (PackedGram.pattern row25301Code.edges)
    (row25301Orientation : OrientationData 12).signs row25301Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case25301 : FaceCase 12 Order12.bounds tab12 where
  index := 25301
  code := row25301Code
  orientation := row25301Orientation
  cuts := row25301Cuts
  tree := tree25301
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree25301_checked

def row25305Code : RotationCode := ⟨"12 bcd,adef,agh,ahieb,bdGj,bkl,cIEJ,cKLd,dLG,eGk,fjH,fHI",12,0xa1001210002100204001408400444145,[0x1191b28407,0x338804,0x8c03,0x1c613,0xd77834a17,0x2bce14,0x20c23,0xaa49025,0x1d233,0x99d5635,0xeacd845,0xd951e55,0x85dc64,0x436064,0x8b1274,0x7da274,0x49a83,0x32693,0xb3e8a4,0xabaeb4]⟩

def row25305Orientation : OrientationData 12 := .signed 0x838cd0000000000000000000000000000000000000000000000000000000000000000000000000000051033800000000000000000000000000000000000000220204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001019c200000071002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c00000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,22,0⟩,⟨0,15,22,17,0⟩,⟨0,14,17,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,18,2⟩,⟨7,11,18,20,2⟩,⟨15,5,15,7,1⟩,⟨14,8,7,9,3⟩,⟨14,17,9,12,7⟩,⟨10,9,19,21,3⟩,⟨10,19,21,14,4⟩,⟨1,12,14,6,0⟩,⟨6,13,6,8,2⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩]

def row25305Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨12, [4, 17, 9, 19], 1⟩,
    .sector ⟨12, [4, 17, 9, 19], 2⟩,
    .fan ⟨6,8,2,0⟩]

def tree25305 : CoherenceTree 12 := .box (.split 1 0x8240 0 7 (187724690823300) (.close 35 0x87408720842074207483708280728042704282714280718084708740824087208420742074838073708282718240213087208073874082408720807332708240872080737042) (.close 2 0x70424270))

set_option maxHeartbeats 2000000 in
theorem tree25305_checked : tree25305.withAngles (PackedGram.pattern row25305Code.edges)
    (row25305Orientation : OrientationData 12).signs row25305Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case25305 : FaceCase 12 Order12.bounds tab12 where
  index := 25305
  code := row25305Code
  orientation := row25305Orientation
  cuts := row25305Cuts
  tree := tree25305
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree25305_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
