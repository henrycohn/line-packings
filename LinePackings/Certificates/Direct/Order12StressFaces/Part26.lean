module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Box15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Box14

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row11338Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bjGk,clg,cfJEh,dgK,dLj,eiG,eHl,fkI",12,0x481000204012100004041018401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x8940c25,0x78cd235,0x31443,0x2da53,0x10bd5c65,0xfa5a275,0xa3da84,0x36483,0x4d893,0x63aa94,0xc9c6ca5,0x17849ab5]⟩

def row11338Orientation : OrientationData 12 := .signed 0x44a0725031c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044891c0000000000091847000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051031c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006288900000000000000000000000000000000000000000000000000000001840080000000000041141000000000000000000000000000000000404504000000000004184700000122041500204408010000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,20,0⟩,⟨0,11,20,22,0⟩,⟨0,16,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,17,16,18,2⟩,⟨6,13,18,8,2⟩,⟨12,5,13,15,1⟩,⟨11,7,7,17,3⟩,⟨16,14,19,12,9⟩,⟨1,15,12,14,0⟩,⟨10,4,21,23,1⟩,⟨17,9,11,13,5⟩,⟨5,3,1,7,3⟩]

def row11338Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 13, 20], 1⟩,
    .sector ⟨8, [2, 18, 13, 20], 2⟩,
    .sector ⟨12, [4, 10, 19, 9, 14], 2⟩,
    .sector ⟨12, [4, 10, 19, 9, 14], 3⟩,
    .sector ⟨12, [4, 10, 19, 9, 14], 4⟩,
    .sector ⟨12, [10, 19, 9, 14, 4], 1⟩,
    .sector ⟨12, [10, 19, 9, 14, 4], 2⟩,
    .sector ⟨12, [10, 19, 9, 14, 4], 3⟩,
    .sector ⟨12, [19, 9, 14, 4, 10], 2⟩,
    .sector ⟨12, [9, 14, 4, 10, 19], 1⟩,
    .sector ⟨14, [6, 12, 21], 1⟩,
    .sector ⟨16, [6, 23, 18], 2⟩,
    .sector ⟨18, [8, 16, 13], 1⟩,
    .sector ⟨22, [10, 20, 17], 2⟩]

def tree11338 : CoherenceTree 12 := .split (206743370393976) (.box (.close 38 0x81434392936292418450854021303210426591652165819351735463506260529342534250426031402121303210219463545463439291729342534221305320321021765164504243712140)) (.split (208221114021707) (.box (.close 26 0x54323210436542652194536491735463439293629342534221303210436521949172534221305320321021975364504243712140)) (.split (208959985835573) (.box (.close 21 0x439884534392936253423210436542652194917354639342534221305320321021975364504243712140)) (.box (.close 32 0x31202194325491735463934253423210436542652194546353423210437591759564546351636392934253422140532032102197536451645062437140212140))))

set_option maxHeartbeats 2000000 in
theorem tree11338_checked : tree11338.withAngles (PackedGram.pattern row11338Code.edges)
    (row11338Orientation : OrientationData 12).signs row11338Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case11338 : FaceCase 12 Order12.bounds tab12 where
  index := 11338
  code := row11338Code
  orientation := row11338Orientation
  cuts := row11338Cuts
  tree := tree11338
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11338_checked

def row11348Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bjGkl,clHI,cJEK,dKF,dFj,eiG,eGHl,ekf",12,0x401400284012100084021008401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x82dc64,0x7aa274,0x51a83,0x36483,0x5a883,0x4d893,0x32a93,0x56e93,0x7d2ca4,0xbd5cb4]⟩

def row11348Orientation : OrientationData 12 := .signed 0x1f4b4c00000000000b510f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f654c0000000000000000000000000000000000000000000000000000000000005564040000048ab0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053e930000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064e29271524000000000000000000000000000000000000000000000000000000000000000000000001b24380000008c9a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082dcb0000000000000000000000000000645490000000000022462400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,14,8,22,0⟩,⟨0,18,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,9,16,18,2⟩,⟨6,13,18,8,2⟩,⟨14,12,8,20,13⟩,⟨18,5,20,15,1⟩,⟨18,11,15,10,7⟩,⟨8,7,17,19,3⟩,⟨8,15,19,12,4⟩,⟨1,16,12,21,0⟩,⟨1,19,21,14,0⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩,⟨16,17,9,21,12⟩]

def row11348Cuts : List (AngleCut 12) := [.sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨6, [16, 2, 0, 14], 1⟩,
    .sector ⟨8, [2, 18, 13, 20, 22], 2⟩,
    .sector ⟨8, [2, 18, 13, 20, 22], 3⟩,
    .sector ⟨8, [2, 18, 13, 20, 22], 4⟩,
    .sector ⟨8, [18, 13, 20, 22, 2], 3⟩,
    .sector ⟨10, [4, 22, 15, 17], 1⟩,
    .sector ⟨10, [4, 22, 15, 17], 2⟩,
    .sector ⟨10, [22, 15, 17, 4], 1⟩,
    .sector ⟨10, [22, 15, 17, 4], 2⟩,
    .sector ⟨10, [15, 17, 4, 22], 1⟩,
    .sector ⟨12, [4, 19, 9, 21], 2⟩,
    .sector ⟨16, [11, 18, 6], 1⟩,
    .sector ⟨18, [8, 16, 13], 1⟩,
    .sector ⟨18, [16, 13, 8], 1⟩,
    .sector ⟨20, [8, 13, 15, 22], 2⟩,
    .sector ⟨20, [13, 15, 22, 8], 1⟩,
    .sector ⟨22, [8, 20, 10], 2⟩,
    .fan ⟨12,19,9,21⟩,
    .fan ⟨20,22,8,13⟩]

def tree11348 : CoherenceTree 12 := .split (206743370393976) (.box (.close 25 0x8597958787b6b7a6b8769785768597ba76ba95baa5b865b8a5b76587a8b687b6a896b786b876b761876186b997a4b96476a1)) (.split (208221114021707) (.box (.close 32 0x42969286428684769276827672b597857685876597ba76ba95baa5b865b8a5b7a8b687b6a896b296b786928682b576a1876176ba86b9b29697a4b9647642b741)) (.box (.close 28 0x65baa5b865b8b8a7a58787b6b7a6b7867685a875a5b476baa8b9a5b865b8a8b687b6a896b7865486847676a1876176ba86b9b9647642b741)))

set_option maxHeartbeats 2000000 in
theorem tree11348_checked : tree11348.withAngles (PackedGram.pattern row11348Code.edges)
    (row11348Orientation : OrientationData 12).signs row11348Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case11348 : FaceCase 12 Order12.bounds tab12 where
  index := 11348
  code := row11348Code
  orientation := row11348Orientation
  cuts := row11348Cuts
  tree := tree11348
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11348_checked

def row11350Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bjGkl,clHI,cJEK,dKLF,dFj,eiG,eGH,eHf",12,0x21400284012100084021008401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x82dc64,0x7aa274,0x51a83,0x36483,0xb3e884,0x4d893,0x32a93,0xabae94,0x3eca3,0x5dcb3]⟩

def row11350Orientation : OrientationData 12 := .signed 0x556404000000000000000000000000000000000b20410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d56080000000000000000000000000000000000000068d4340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064e2900000044a0725031c0000000000000000000000000000000000000000000000000000000000001b24380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000838cb0000000000000000000000000000000000000000000000000000000000000000000000000000051031c000000000000000000000000000000000000000000000000000000000000186708730820000000000000000000000000000000000000000000000000000000000001219c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,14,8,22,0⟩,⟨0,18,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,9,16,18,2⟩,⟨6,13,18,8,2⟩,⟨14,12,8,20,13⟩,⟨14,5,20,15,1⟩,⟨18,11,15,10,7⟩,⟨8,7,17,19,3⟩,⟨8,15,19,12,4⟩,⟨1,16,12,21,0⟩,⟨1,17,21,14,0⟩,⟨10,19,14,11,6⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]

def row11350Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 13, 20, 22], 1⟩,
    .sector ⟨8, [2, 18, 13, 20, 22], 2⟩,
    .sector ⟨8, [2, 18, 13, 20, 22], 3⟩,
    .sector ⟨8, [2, 18, 13, 20, 22], 4⟩,
    .sector ⟨8, [18, 13, 20, 22, 2], 3⟩,
    .sector ⟨8, [13, 20, 22, 2, 18], 2⟩,
    .sector ⟨8, [20, 22, 2, 18, 13], 1⟩,
    .sector ⟨10, [4, 22, 15, 17], 2⟩,
    .sector ⟨10, [22, 15, 17, 4], 2⟩,
    .sector ⟨10, [15, 17, 4, 22], 1⟩,
    .sector ⟨12, [4, 19, 9, 21], 2⟩,
    .sector ⟨14, [6, 21, 23, 11], 1⟩,
    .sector ⟨14, [6, 21, 23, 11], 2⟩,
    .sector ⟨14, [21, 23, 11, 6], 2⟩,
    .sector ⟨16, [6, 11, 18], 2⟩,
    .sector ⟨18, [8, 16, 13], 1⟩,
    .sector ⟨20, [13, 15, 8], 1⟩,
    .sector ⟨22, [8, 15, 10], 2⟩,
    .fan ⟨12,19,9,21⟩]

def tree11350 : CoherenceTree 12 := .split (206743370393976) (.box (.close 35 0x74a6749676949783748374a2a271a2612130321043a993b8b39887b693b684963276b96486b37493b6432130321086b9a3b963b993b897b693b697a6a276217663b4637276a1)) (.box (.split 8 0x97a676a1765165a151a763b451b46372 6 8 (-147665630199069) (.close 3 0x869486b98496) (.close 12 0xa031a397978397a1a3b993b897b693b6b64363b887b686b9)))

set_option maxHeartbeats 2000000 in
theorem tree11350_checked : tree11350.withAngles (PackedGram.pattern row11350Code.edges)
    (row11350Orientation : OrientationData 12).signs row11350Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case11350 : FaceCase 12 Order12.bounds tab12 where
  index := 11350
  code := row11350Code
  orientation := row11350Orientation
  cuts := row11350Cuts
  tree := tree11350
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11350_checked

def tree11355 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11355_0) (box11355_1)) (.split (204896190859312) (box11355_2) (box11355_3))) (.split (206004498580110) (.split (205635062673177) (box11355_4) (box11355_5)) (.split (206373934487043) (box11355_6) (box11355_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11355_8) (box11355_9)) (.split (207851678114774) (box11355_10) (box11355_11))) (.split (208959985835573) (.split (208590549928640) (box11355_12) (box11355_13)) (.split (209329421742506) (box11355_14) (box11355_15))))

theorem tree11355_checked : tree11355.withAngles row11355Pattern row11355Orientation.signs row11355Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11355_0_checked box11355_1_checked) (CoherenceTree.withAngles_split_of box11355_2_checked box11355_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11355_4_checked box11355_5_checked) (CoherenceTree.withAngles_split_of box11355_6_checked box11355_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11355_8_checked box11355_9_checked) (CoherenceTree.withAngles_split_of box11355_10_checked box11355_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11355_12_checked box11355_13_checked) (CoherenceTree.withAngles_split_of box11355_14_checked box11355_15_checked))))

def case11355 : FaceCase 12 Order12.bounds tab12 where
  index := 11355
  code := ⟨"12 bcd,ade,afg,ahib,bjGkl,clI,cJEK,dKL,dFj,eiG,eGH,eHf",12,0x21400284012100084001008401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x105ddc65,0xfb2a275,0x51a83,0x36483,0xb3e884,0x4d893,0x32a93,0xabae94]⟩
  orientation := row11355Orientation
  cuts := row11355Cuts
  tree := tree11355
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11355_checked

def row11356Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bjGkl,clI,cJEK,dKL,dFj,eiG,eGHl,ekHf",12,0x421400284012100084001008401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x105ddc65,0xfb2a275,0x51a83,0x36483,0x5a883,0x4d893,0x32a93,0x56e93,0x5eae3,0x52cf3]⟩

def row11356Orientation : OrientationData 12 := .signed 0x2f574c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b9a0b000000000000000000000017772c000006ee32c00000000000000000000000000000000000000000000000000000000000048ab040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d56080000000000033aa200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064e2900000044a0725031c0000005281c00000000000000000000000000000000000000000000000001b243800000000000000000000000000000000000000000000000004c891c000000000000000000000091847000000000000000000000000000000000000000838cb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081847000000000000000000000000000000000000000730820000000000000000000000000000000000000000000000000000000000001219c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500204408010000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,14,8,22,0⟩,⟨0,11,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,9,16,18,2⟩,⟨6,13,18,8,2⟩,⟨14,12,8,20,13⟩,⟨14,19,20,22,8⟩,⟨11,7,7,17,3⟩,⟨11,5,15,7,1⟩,⟨8,15,19,12,4⟩,⟨1,16,12,21,0⟩,⟨1,18,21,14,0⟩,⟨10,4,23,11,1⟩,⟨7,3,7,3,1⟩,⟨16,17,9,21,12⟩]

def row11356Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨6, [16, 2, 0, 14], 1⟩,
    .sector ⟨8, [2, 18, 13, 20, 22], 1⟩,
    .sector ⟨8, [2, 18, 13, 20, 22], 2⟩,
    .sector ⟨8, [2, 18, 13, 20, 22], 3⟩,
    .sector ⟨8, [2, 18, 13, 20, 22], 4⟩,
    .sector ⟨8, [18, 13, 20, 22, 2], 3⟩,
    .sector ⟨10, [4, 22, 17], 1⟩,
    .sector ⟨10, [22, 17, 4], 1⟩,
    .sector ⟨12, [4, 19, 9, 21], 2⟩,
    .sector ⟨14, [6, 21, 23], 1⟩,
    .sector ⟨14, [6, 21, 23], 2⟩,
    .sector ⟨16, [6, 11, 18], 2⟩,
    .sector ⟨16, [11, 18, 6], 1⟩,
    .sector ⟨18, [16, 13, 8], 1⟩,
    .sector ⟨20, [13, 15, 22, 8], 1⟩,
    .fan ⟨12,19,9,21⟩,
    .fan ⟨20,22,8,13⟩,
    .fan ⟨22,8,20,15⟩]

def tree11356 : CoherenceTree 12 := .split (206743370393976) (.box (.split 11 0x214097ba76ba75b997b672b697b463b476a4b96476a1 8 10 (-10912966907940) (.split 9 0x93ba63a7a3b7b36163a787a986a9a3b7b361 2 7 (-29119287344850) (.close 22 0x987387a1876193baa3b7b37661748193a873716393ba63baa3b963b9a3b7b37663b9b376637272b5b2969276) (.close 15 0x763163b993b6b37663947164637243726172713272617241213032102176)) (.split 17 0x869493baa8b984968694b36163a784968694a3b78496b36163a786a984a9a3b7b361 1 8 (123511014105853) (.close 3 0x967497838761) (.close 5 0x9783938181a991838761)))) (.split (208221114021707) (.box (.close 25 0x978387618193716393ba63ba63b9a3b763a7b39793baa3b9a3b7b39797b69374b36197ba76ba97b476b463b461b4b174b964)) (.box (.close 26 0x978393baa3b7b37687b3b89393ba63b9a3b7b37663baa3b963b9a3b7b39763a193baa3b7b36197ba97b676b463b461b4b174b964)))

set_option maxHeartbeats 2000000 in
theorem tree11356_checked : tree11356.withAngles (PackedGram.pattern row11356Code.edges)
    (row11356Orientation : OrientationData 12).signs row11356Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case11356 : FaceCase 12 Order12.bounds tab12 where
  index := 11356
  code := row11356Code
  orientation := row11356Orientation
  cuts := row11356Cuts
  tree := tree11356
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11356_checked

def row11357Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bjGkl,clI,cJEK,dKLi,dhFj,eiG,eGH,eHf",12,0x21400284012100484001008401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x41c63,0x3e273,0x51a83,0x36483,0xb3e884,0x4d893,0x32a93,0xabae94,0x8beca4,0xbba0b4]⟩

def row11357Orientation : OrientationData 12 := .signed 0xb510f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b20410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,14,8,22,0⟩,⟨0,18,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,9,16,18,2⟩,⟨6,13,18,8,2⟩,⟨14,12,8,20,13⟩,⟨14,5,20,15,1⟩,⟨18,11,15,17,7⟩,⟨8,7,17,19,3⟩,⟨8,15,19,12,4⟩,⟨1,16,12,21,0⟩,⟨1,17,21,14,0⟩,⟨10,19,14,16,6⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]

def row11357Cuts : List (AngleCut 12) := [.sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 13, 20, 22], 1⟩,
    .sector ⟨8, [2, 18, 13, 20, 22], 3⟩,
    .sector ⟨8, [2, 18, 13, 20, 22], 4⟩,
    .sector ⟨8, [18, 13, 20, 22, 2], 3⟩,
    .sector ⟨8, [20, 22, 2, 18, 13], 1⟩,
    .sector ⟨16, [14, 11, 18, 6], 2⟩,
    .fan ⟨12,19,9,21⟩]

def tree11357 : CoherenceTree 12 := .box (.close 8 0x71a991a7a197a1b497a171a9ba9797a1)

set_option maxHeartbeats 2000000 in
theorem tree11357_checked : tree11357.withAngles (PackedGram.pattern row11357Code.edges)
    (row11357Orientation : OrientationData 12).signs row11357Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case11357 : FaceCase 12 Order12.bounds tab12 where
  index := 11357
  code := row11357Code
  orientation := row11357Orientation
  cuts := row11357Cuts
  tree := tree11357
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11357_checked

def row11359Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bjGkl,clI,cJEK,dKi,dhFj,eiG,eGHl,ekf",12,0x401400284012100484001008401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x41c63,0x3e273,0x51a83,0x36483,0x5a883,0x4d893,0x32a93,0x56e93,0x117d2ca5,0x17aba0b5]⟩

def row11359Orientation : OrientationData 12 := .unsigned

def row11359Cuts : List (AngleCut 12) := [.sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 13, 20, 22], 1⟩,
    .sector ⟨8, [2, 18, 13, 20, 22], 3⟩,
    .sector ⟨16, [14, 11, 18, 6], 2⟩,
    .fan ⟨12,19,9,21⟩]

def tree11359 : CoherenceTree 12 := .box (.close 6 0xa97171a991a7a19797a171a9)

set_option maxHeartbeats 2000000 in
theorem tree11359_checked : tree11359.withAngles (PackedGram.pattern row11359Code.edges)
    (row11359Orientation : OrientationData 12).signs row11359Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case11359 : FaceCase 12 Order12.bounds tab12 where
  index := 11359
  code := row11359Code
  orientation := row11359Orientation
  cuts := row11359Cuts
  tree := tree11359
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11359_checked

def row11360Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bjGkl,clI,cJEKh,dgK,dFj,eiG,eGHl,ekf",12,0x401400284012100084041008401004145,[0x8ab20406,0x6730805,0x8c03,0x1c613,0x69baca16,0x56bce15,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x20bbd5c66,0x1f4b2a276,0x51a83,0x36483,0x5a883,0x4d893,0x32a93,0x56e93,0x3aac3,0x51ed3]⟩

def row11360Orientation : OrientationData 12 := .unsigned

def row11360Cuts : List (AngleCut 12) := [.sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 13, 20, 22], 1⟩,
    .sector ⟨12, [19, 9, 21, 14, 4], 3⟩,
    .fan ⟨20,8,13,15⟩]

def tree11360 : CoherenceTree 12 := .box (.close 1 0x9174)

set_option maxHeartbeats 2000000 in
theorem tree11360_checked : tree11360.withAngles (PackedGram.pattern row11360Code.edges)
    (row11360Orientation : OrientationData 12).signs row11360Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case11360 : FaceCase 12 Order12.bounds tab12 where
  index := 11360
  code := row11360Code
  orientation := row11360Orientation
  cuts := row11360Cuts
  tree := tree11360
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11360_checked

def tree11384 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11384_0) (box11384_1)) (.split (204896190859312) (box11384_2) (box11384_3))) (.split (206004498580110) (.split (205635062673177) (box11384_4) (box11384_5)) (.split (206373934487043) (box11384_6) (box11384_7)))) (.split (208221114021707) (.split (207482242207841) (box11384_8) (box11384_9)) (box11384_10))

theorem tree11384_checked : tree11384.withAngles row11384Pattern row11384Orientation.signs row11384Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11384_0_checked box11384_1_checked) (CoherenceTree.withAngles_split_of box11384_2_checked box11384_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11384_4_checked box11384_5_checked) (CoherenceTree.withAngles_split_of box11384_6_checked box11384_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11384_8_checked box11384_9_checked) box11384_10_checked))

def case11384 : FaceCase 12 Order12.bounds tab12 where
  index := 11384
  code := ⟨"12 bcd,ade,afg,ahib,bjf,ceHI,cIk,dkJF,dFGl,elH,gLh,iKj",12,0x940000140008100284021000411004145,[0x4520405,0xcea30806,0x8c03,0x1c613,0x34aca15,0xadabce16,0x112b40c26,0xf1bcd236,0x645444,0x5c1a54,0x82dc64,0x7aa274,0x53e484,0x9b9694,0xa5e2c4,0x85aad4,0x9de8e4,0xada4f4]⟩
  orientation := row11384Orientation
  cuts := row11384Cuts
  tree := tree11384
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11384_checked

def row11385Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bjf,ceHI,cIk,dkJF,dFGl,elKH,gLJh,iKj",12,0x940002140008100284021000411004145,[0x4520405,0xcea30806,0x8c03,0x1c613,0x34aca15,0xadabce16,0x112b40c26,0xf1bcd236,0x645444,0x5c1a54,0x82dc64,0x7aa274,0x53e484,0x9b9694,0xa5e2c4,0x85aad4,0x4e8e3,0x564f3,0x56d23,0x5e933]⟩

def row11385Orientation : OrientationData 12 := .signed 0x652ef00000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f163c000000000000000000000015a0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027474400000000000000000000000000000000000000000000000000000000000000000000000000000000005d4608000000000000000048ea0800000000000000000000000000028c208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224725031c000000000000000000000053e4d00000000000000000000000000000000000000000000000000000000000015490d00000000000000000000004c891c000000000000000000000091847000000000000000000000000000000000000000838cb00000000000000000000000000000000008c8a40000000000000000000000000000000000000051031c0000060241c0000000000081847000000000000000000000000000000000186708730820000000000000000000000000000000000000000000000000000000000001219c2000001019c20000007100200000000000000000000000000000000000000000000000000000004cc20800000580308000001840080000000000022901000000000000000000000000000000000000000000000000004184700000122041500204000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,15,16,22,2⟩,⟨6,18,22,18,2⟩,⟨12,17,18,15,8⟩,⟨12,11,15,10,7⟩,⟨8,14,17,12,4⟩,⟨1,16,20,14,0⟩,⟨10,13,14,11,6⟩,⟨10,9,11,16,5⟩,⟨15,5,13,21,1⟩,⟨11,7,7,17,3⟩,⟨14,19,23,20,12⟩,⟨13,4,9,11,1⟩,⟨5,3,1,7,3⟩]

def row11385Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨6, [16, 2, 0, 14], 1⟩,
    .sector ⟨8, [2, 18, 10], 1⟩,
    .sector ⟨10, [4, 8, 15, 17], 1⟩,
    .sector ⟨10, [4, 8, 15, 17], 2⟩,
    .sector ⟨10, [4, 8, 15, 17], 3⟩,
    .sector ⟨10, [8, 15, 17, 4], 2⟩,
    .sector ⟨10, [15, 17, 4, 8], 1⟩,
    .sector ⟨12, [4, 17, 20], 2⟩,
    .sector ⟨14, [6, 20, 19, 11], 2⟩,
    .sector ⟨14, [20, 19, 11, 6], 2⟩,
    .sector ⟨14, [19, 11, 6, 20], 1⟩,
    .sector ⟨16, [6, 11, 13, 22], 2⟩,
    .sector ⟨16, [6, 11, 13, 22], 3⟩,
    .sector ⟨16, [11, 13, 22, 6], 2⟩,
    .sector ⟨18, [8, 22, 21, 15], 1⟩,
    .sector ⟨18, [8, 22, 21, 15], 2⟩,
    .sector ⟨20, [12, 23, 19, 14], 2⟩,
    .sector ⟨20, [12, 23, 19, 14], 3⟩,
    .sector ⟨22, [16, 21, 18], 2⟩,
    .fan ⟨20,23,19,14⟩]

def tree11385 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.box (.split 32 0x8271213092a7b687a2768732763282713270b4a574a5827381437062873260327081827121304398a59774959854326095b7817381436032438195ba8796b275 2 9 (-12984582858846) (.close 3 0x849393729862) (.close 16 0x312021b7b2a63296a25492544297925442b7b2a69286a2979254428782939286))) (.box (.close 52 0x928692548293429398439243827132412130432042979286327674a59254829398438143873276328271403121304398a597428792863276984381438732763282712130439895b7327674a574838273984381438732763295ba92a78796a2763276763243813270))) (.box (.close 109 0x603260713261706176216321716072302130612076103210619860988196917621769076914381437032908198617061617071607230213076104398619860988196809690766032908198617061918061707160619860988196709632769076984391438143607290627632703260329081708161b881969286918632768271617061b84398984391438143b1726072873276327032603270818271903121304398b687b286327682738173984391438143873276328271875061302130439892a7b6878796a2763276b2a5b173984381437632603243813270))

set_option maxHeartbeats 2000000 in
theorem tree11385_checked : tree11385.withAngles (PackedGram.pattern row11385Code.edges)
    (row11385Orientation : OrientationData 12).signs row11385Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case11385 : FaceCase 12 Order12.bounds tab12 where
  index := 11385
  code := row11385Code
  orientation := row11385Orientation
  cuts := row11385Cuts
  tree := tree11385
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11385_checked

def tree11387 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11387_0) (box11387_1)) (.split (204896190859312) (box11387_2) (box11387_3))) (.split (206004498580110) (.split (205635062673177) (box11387_4) (box11387_5)) (.split (206373934487043) (box11387_6) (box11387_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11387_8) (box11387_9)) (.split (207851678114774) (box11387_10) (box11387_11))) (.split (208959985835573) (.split (208590549928640) (box11387_12) (box11387_13)) (box11387_14)))

theorem tree11387_checked : tree11387.withAngles row11387Pattern row11387Orientation.signs row11387Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11387_0_checked box11387_1_checked) (CoherenceTree.withAngles_split_of box11387_2_checked box11387_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11387_4_checked box11387_5_checked) (CoherenceTree.withAngles_split_of box11387_6_checked box11387_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11387_8_checked box11387_9_checked) (CoherenceTree.withAngles_split_of box11387_10_checked box11387_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11387_12_checked box11387_13_checked) box11387_14_checked)))

def case11387 : FaceCase 12 Order12.bounds tab12 where
  index := 11387
  code := ⟨"12 bcd,ade,afg,ahib,bjf,ceHI,cIkl,dlF,dFGK,eKL,gIJ,gJh",12,0x214002840000100284021000411004145,[0x4520405,0xceb30806,0x8c03,0x1c613,0x34aca15,0xadbbce16,0x112ac0c26,0xf1a4d236,0x645444,0x5c1a54,0x82dc64,0x7aa274,0xa7de485,0x13b39695,0x522c3,0xb4e8c4,0x42ad3,0xacaed4]⟩
  orientation := row11387Orientation
  cuts := row11387Cuts
  tree := tree11387
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11387_checked

def row11388Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bjf,ceHI,cIkl,dlF,dFGK,eKL,gIJl,gkJh",12,0x614002840000100284021000411004145,[0x4520405,0xceb30806,0x8c03,0x1c613,0x34aca15,0xadbbce16,0x112ac0c26,0xf1a4d236,0x645444,0x5c1a54,0x82dc64,0x7aa274,0xa7de485,0x13b39695,0x522c3,0x5a8c3,0x42ad3,0x56ed3,0x5eb23,0x52d33]⟩

def row11388Orientation : OrientationData 12 := .signed 0x2f594c000000000000000000000000000000000000000000000000000000000000000000000006f2434000000000000000000000000000000000000000000000000000000000000000001759820000000000000000123ac200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044891c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051031c0000060241c0000000000081847000000000000000000000000000000000186708730820000000000000000000000000000000000000000000000000000000000001219c2000001019c20000007100200000000000000000628890000000000000000000000000000000004cc20800000000000000001840080000000000022901000000000000000000000000000000000000000000000000004184700000122041500204408010000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,16,16,21,2⟩,⟨6,18,21,18,2⟩,⟨12,5,23,15,1⟩,⟨12,11,15,10,7⟩,⟨8,14,17,12,4⟩,⟨1,15,12,22,0⟩,⟨1,13,22,14,0⟩,⟨10,9,11,16,5⟩,⟨16,17,13,21,16⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨11,7,7,17,3⟩,⟨15,19,20,22,12⟩]

def row11388Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨6, [16, 2, 0, 14], 1⟩,
    .sector ⟨8, [2, 18, 10], 1⟩,
    .sector ⟨10, [4, 8, 15, 17], 1⟩,
    .sector ⟨10, [4, 8, 15, 17], 2⟩,
    .sector ⟨10, [8, 15, 17, 4], 2⟩,
    .sector ⟨10, [15, 17, 4, 8], 1⟩,
    .sector ⟨12, [4, 17, 20, 22], 1⟩,
    .sector ⟨12, [4, 17, 20, 22], 2⟩,
    .sector ⟨12, [4, 17, 20, 22], 3⟩,
    .sector ⟨14, [6, 22, 11], 1⟩,
    .sector ⟨14, [22, 11, 6], 1⟩,
    .sector ⟨16, [6, 11, 13, 21], 2⟩,
    .sector ⟨16, [11, 13, 21, 6], 2⟩,
    .sector ⟨18, [8, 21, 23], 1⟩,
    .sector ⟨18, [8, 21, 23], 2⟩,
    .sector ⟨20, [17, 19, 22, 12], 1⟩,
    .sector ⟨22, [12, 20, 19, 14], 3⟩,
    .sector ⟨22, [20, 19, 14, 12], 2⟩,
    .fan ⟨20,22,12,17⟩,
    .fan ⟨22,12,20,19⟩]

def tree11388 : CoherenceTree 12 := .split (206743370393976) (.box (.close 40 0x6430642063204320421060984098809690844062645260324031658021304310321090b86498609842a774a5b084908474639041403121304310321098ba64baa4b964b965b840b8b49821a798b6b083)) (.box (.close 87 0x64206498609840988496809690769084986464527632703260323241403197606540432090b850b86098809670966584b08490844263906264527632703260324031402121304320609842a79286327674a5658474639062645276326032827140312130432092ba87b9a4b9a4b890b8b498649842a797b687a6b276327674a5b08474638143b07276324381403198ba64baa4b964b965b8a4b843b8b49898b692a63276814365a2b37276323270))

set_option maxHeartbeats 2000000 in
theorem tree11388_checked : tree11388.withAngles (PackedGram.pattern row11388Code.edges)
    (row11388Orientation : OrientationData 12).signs row11388Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case11388 : FaceCase 12 Order12.bounds tab12 where
  index := 11388
  code := row11388Code
  orientation := row11388Orientation
  cuts := row11388Cuts
  tree := tree11388
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11388_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
