module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box10

/-! # Ordered-face row 21981

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21981 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box21981_0) (.split (206004498580110) (box21981_1) (box21981_2))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box21981_3) (box21981_4)) (.split (207851678114774) (box21981_5) (box21981_6))) (.split (208959985835573) (.split (208590549928640) (box21981_7) (box21981_8)) (.split (209329421742506) (box21981_9) (box21981_10))))

theorem tree21981_checked : tree21981.withAngles row21981Pattern row21981Orientation.signs row21981Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21981_0_checked (CoherenceTree.withAngles_split_of box21981_1_checked box21981_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21981_3_checked box21981_4_checked) (CoherenceTree.withAngles_split_of box21981_5_checked box21981_6_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21981_7_checked box21981_8_checked) (CoherenceTree.withAngles_split_of box21981_9_checked box21981_10_checked))))

def case21981 : FaceCase 12 Order12.bounds tab12 where
  index := 21981
  code := ⟨"12 bcd,adef,afgh,aijb,bGk,bklc,cJEh,cgi,dhKL,dLG,eIf,fIJ",12,0x281000814002040404040408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0x551024,0x79b1235,0x4d5634,0xc9d9445,0x39843,0xbbc9a55,0x35e53,0x95e064,0x8da674,0x148bda85,0xc742a95,0xb468a4,0xac2eb4]⟩
  orientation := row21981Orientation
  cuts := row21981Cuts
  tree := tree21981
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21981_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
