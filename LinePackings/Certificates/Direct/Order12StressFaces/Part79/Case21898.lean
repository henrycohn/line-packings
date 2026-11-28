module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Box11

/-! # Ordered-face row 21898

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21898 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box21898_0) (box21898_1)) (.split (204896190859312) (box21898_2) (box21898_3))) (.split (206004498580110) (.split (205635062673177) (box21898_4) (box21898_5)) (.split (206373934487043) (box21898_6) (box21898_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box21898_8) (box21898_9)) (box21898_10)) (box21898_11))

theorem tree21898_checked : tree21898.withAngles row21898Pattern row21898Orientation.signs row21898Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21898_0_checked box21898_1_checked) (CoherenceTree.withAngles_split_of box21898_2_checked box21898_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21898_4_checked box21898_5_checked) (CoherenceTree.withAngles_split_of box21898_6_checked box21898_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21898_8_checked box21898_9_checked) box21898_10_checked) box21898_11_checked))

def case21898 : FaceCase 12 Order12.bounds tab12 where
  index := 21898
  code := ⟨"12 bcd,adef,afgh,aijb,bGHk,bklc,cJE,cEi,dhKL,dLG,eIf,fIJ",12,0x281000814002040404008408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0x551024,0x79b1235,0x4d5634,0xc9d9445,0x725844,0xbbc9a55,0x6a1e54,0x95e064,0x8da674,0xa45e84,0x742a94,0xb468a4,0xac2eb4]⟩
  orientation := row21898Orientation
  cuts := row21898Cuts
  tree := tree21898
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21898_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
