module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08

/-! # Ordered-face row 30612

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30612 : CoherenceTree 12 := .split (206743370393976) (box30612_0) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30612_1) (box30612_2)) (.split (207851678114774) (box30612_3) (box30612_4))) (.split (208959985835573) (.split (208590549928640) (box30612_5) (box30612_6)) (.split (209329421742506) (box30612_7) (box30612_8))))

theorem tree30612_checked : tree30612.withAngles row30612Pattern row30612Orientation.signs row30612Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of box30612_0_checked (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30612_1_checked box30612_2_checked) (CoherenceTree.withAngles_split_of box30612_3_checked box30612_4_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30612_5_checked box30612_6_checked) (CoherenceTree.withAngles_split_of box30612_7_checked box30612_8_checked))))

def case30612 : FaceCase 12 Order12.bounds tab12 where
  index := 30612
  code := ⟨"12 bcd,aef,afgh,aij,bkI,blgc,cfJK,cKi,dhEL,dLGk,ejGH,fIJ",12,0x281001284002040424000410401404045,[0x228404,0x6838805,0x48a48c06,0xf3aa4616,0x1aca14,0x57c4e15,0xab45025,0x985d635,0x31443,0x755844,0x2da53,0x6d1e54,0x95e064,0x8da674,0x8be884,0xaba094,0x64eca4,0xbc9ab4,0x566c3,0x4a8d3]⟩
  orientation := row30612Orientation
  cuts := row30612Cuts
  tree := tree30612
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30612_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
