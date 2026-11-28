module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case22940 : FaceCase 12 Order12.bounds tab12 where
  index := 22940
  code := ⟨"12 bcd,adef,afgh,aijb,bjk,bgc,cfJKh,cgl,dlj,diGe,eGL,hKi",12,0x850000084012140004040410401404145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x448c24,0x53271bd1028,0x3cd234,0x4d6d0935638,0x31443,0x39843,0x2da53,0x35e53,0x4a063,0x46673,0xa36484,0x9b2a94,0x75aac4,0xa5ded4]⟩
  orientation := .signed 0x5326800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044a62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,20,2⟩,⟨7,19,20,23,2⟩,⟨7,5,23,17,1⟩,⟨7,15,17,19,2⟩,⟨7,17,19,12,2⟩,⟨10,11,12,4,10⟩,⟨1,18,14,22,0⟩,⟨1,9,22,16,0⟩,⟨1,14,16,6,0⟩,⟨19,13,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨15,8,7,19,3⟩,⟨9,12,11,13,3⟩]
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨8, [2, 18, 20], 1⟩,
    .sector ⟨10, [2, 12, 4], 1⟩,
    .sector ⟨12, [10, 19, 21, 14, 4], 1⟩,
    .sector ⟨18, [6, 16, 13, 8], 2⟩]
  tree := .box (.close 2 0x91656130)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case22946 : FaceCase 12 Order12.bounds tab12 where
  index := 22946
  code := ⟨"12 bcd,adef,afgh,aijb,bjk,bgc,cfJlh,cgli,dhlK,dGe,eLI,gKih",12,0x854000804002140404040410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x532678d1028,0x3cd234,0x4d606935638,0x31443,0x39843,0x2da53,0x35e53,0x14bb6485,0x1365aa95,0x3acc3,0x5ded3,0x42ce3,0x5e2f3,0x56d03,0x5e913]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨12, [10, 19, 22, 14, 4], 2⟩,
    .sector ⟨16, [6, 14, 22, 21], 1⟩,
    .sector ⟨16, [6, 14, 22, 21], 2⟩,
    .sector ⟨18, [6, 13, 8], 1⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 2 0xb3757365)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case23125 : FaceCase 12 Order12.bounds tab12 where
  index := 23125
  code := ⟨"12 bcd,adef,afgh,aijb,bjk,blgc,cfKh,cgKi,dhKL,dLe,eGHI,fIJ",12,0x281000a84000140404040410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x1568d1026,0x3cd234,0x13585d636,0x31443,0x39843,0x2da53,0x35e53,0x95e064,0x8da674,0x28d5de486,0x276532a96,0x3aac3,0x51ed3,0x42ae3,0x522f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 20], 2⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨12, [10, 21, 14, 4], 1⟩,
    .sector ⟨16, [6, 14, 21, 23], 1⟩,
    .sector ⟨16, [6, 14, 21, 23], 2⟩,
    .sector ⟨22, [10, 17, 19], 1⟩,
    .fan ⟨12,14,4,10⟩,
    .fan ⟨14,4,12,21⟩,
    .fan ⟨20,13,15,17⟩]
  tree := .box (.close 8 0x53a885a7a587a37553a2a562a5818561)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case23167 : FaceCase 12 Order12.bounds tab12 where
  index := 23167
  code := ⟨"12 bcd,adef,afgh,aijb,bjk,blgc,cflKh,cgKi,dhK,dLe,eGHI,fJg",12,0x205000a84000140404040410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x55a678d1028,0x3cd234,0x4d60695d638,0x31443,0x39843,0x2da53,0x35e53,0x146de485,0x13b32a95,0x32ca3,0x5dab3,0x3aac3,0x51ed3,0x42ae3,0x522f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 1⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 20], 2⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨12, [10, 22, 21, 14, 4], 2⟩,
    .sector ⟨16, [6, 14, 21], 1⟩,
    .sector ⟨16, [6, 14, 21], 2⟩,
    .fan ⟨12,21,14,4⟩,
    .fan ⟨12,14,4,10⟩,
    .fan ⟨20,13,15,17⟩]
  tree := .box (.close 20 0x302132a02150a2302130a32050a885a7a587a38785a6a086a57673a532a5a562a06285618061a351)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case23388 : FaceCase 12 Order12.bounds tab12 where
  index := 23388
  code := ⟨"12 bcd,adef,afgh,aijb,bjkl,bgc,cfJKh,cgi,dhL,dGke,ejGl,ekI",12,0x480401084002140404040410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x532678d9028,0x3cd234,0x4de06935638,0x31443,0x39843,0x2da53,0x35e53,0x52483,0x5a883,0x4ea93,0x56e93,0x566c3,0xe85eac5,0x14b45ed5,0x4a8d3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨8, [2, 18, 20, 22], 2⟩,
    .sector ⟨12, [4, 10, 19, 21, 14], 3⟩,
    .sector ⟨16, [6, 14, 23], 2⟩,
    .sector ⟨20, [13, 22, 8, 18], 1⟩,
    .fan ⟨20,8,18,13⟩,
    .fan ⟨20,22,8,18⟩]
  tree := .box (.close 10 0x40b9b0a940a990a6b096b694a094b093a062a041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case23448 : FaceCase 12 Order12.bounds tab12 where
  index := 23448
  code := ⟨"12 bcd,adef,afgh,aijb,bjkl,blgc,cfJK,cKi,dhKL,dGe,eGHI,eIf",12,0x81400a84002140404000410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x559024,0x3cd234,0x4dd634,0x31443,0x755844,0x2da53,0x6d1e54,0x24d5de066,0x236532676,0xa36484,0xb46884,0x9b2a94,0xac2e94,0x42ae3,0x522f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 20, 22], 2⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨12, [10, 19, 21, 4], 2⟩,
    .sector ⟨16, [6, 14, 21, 23], 2⟩,
    .sector ⟨18, [6, 13, 8], 1⟩,
    .sector ⟨22, [17, 10, 8], 1⟩]
  tree := .box (.close 8 0xa78575a885a7a563856386a163a16310)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case23690 : FaceCase 12 Order12.bounds tab12 where
  index := 23690
  code := ⟨"12 bcd,adef,afgh,aijb,bkf,begc,cfJlh,cgi,dhl,dGk,ejL,gKi",12,0x844001004002040404040410411404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x8a48c25,0x29023,0x79d5235,0x25633,0x31443,0x39843,0x2da53,0x35e53,0x93569ada068,0x8de88532678,0xb566c4,0x742cc4,0xbc5ed4,0x952ed4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨10, [8, 12, 4, 2], 2⟩,
    .sector ⟨12, [4, 10, 19, 22, 14], 2⟩,
    .sector ⟨12, [10, 19, 22, 14, 4], 1⟩,
    .sector ⟨20, [8, 18, 23], 1⟩]
  tree := .box (.close 2 0x94529420)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case23693 : FaceCase 12 Order12.bounds tab12 where
  index := 23693
  code := ⟨"12 bcd,adef,afgh,aijb,bkf,begc,cfJlh,cgli,dhl,dGk,ejL,gKih",12,0x854001004002040404040410411404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x8a48c25,0x29023,0x79d5235,0x25633,0x31443,0x39843,0x2da53,0x35e53,0x93569ada068,0x8de88532678,0xb566c4,0x3acc3,0x5ded3,0x952ed4,0x42ce3,0x5e2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨10, [8, 12, 4, 2], 2⟩,
    .sector ⟨12, [4, 10, 19, 22, 14], 2⟩,
    .sector ⟨12, [10, 19, 22, 14, 4], 1⟩,
    .sector ⟨20, [8, 18, 23], 1⟩]
  tree := .box (.close 2 0x94529420)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case23800 : FaceCase 12 Order12.bounds tab12 where
  index := 23800
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,bgc,cfJKh,cgKi,dhKL,dLG,eGHI,eIJ",12,0x280400a84002040404040410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x1146c8c26,0x14c9d9026,0xf3655236,0x137935636,0x31443,0x39843,0x2da53,0x35e53,0x95e064,0x8da674,0xb46884,0xac2e94,0x3aac3,0x51ed3,0x42ae3,0x522f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 1⟩,
    .sector ⟨12, [19, 21, 14, 4, 10], 1⟩,
    .sector ⟨16, [6, 14, 21, 23], 2⟩,
    .sector ⟨22, [8, 17, 19], 2⟩]
  tree := .box (.close 1 0xa493)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case23804 : FaceCase 12 Order12.bounds tab12 where
  index := 23804
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,bgc,cfJKh,cgi,dhKL,dLG,eGI,eIJ",12,0x280400884002040404040410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x1146c8c26,0x14c9d9026,0xf3655236,0x137935636,0x31443,0x39843,0x2da53,0x35e53,0x95e064,0x8da674,0xb46884,0xac2e94,0x742ac4,0xa45ed4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 1⟩,
    .sector ⟨12, [19, 21, 14, 4, 10], 1⟩,
    .sector ⟨16, [6, 14, 21, 23], 2⟩,
    .sector ⟨22, [8, 17, 19], 2⟩]
  tree := .box (.close 1 0xa493)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case23805 : FaceCase 12 Order12.bounds tab12 where
  index := 23805
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,bgc,cfKLh,cgLi,dhLj,dik,ejG,eGHI",12,0xa8401084010040404040410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x8a48c25,0x532b38d9028,0x79d5235,0x4de12a35638,0x31443,0x39843,0x2da53,0x35e53,0x4a063,0x46673,0xb36884,0xab2e94,0x3aec3,0x59ed3,0x42ee3,0x5a2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨8, [2, 20, 22], 1⟩,
    .sector ⟨12, [4, 10, 21, 23, 14], 2⟩,
    .sector ⟨12, [10, 21, 23, 14, 4], 1⟩,
    .sector ⟨12, [10, 21, 23, 14, 4], 2⟩,
    .sector ⟨12, [21, 23, 14, 4, 10], 1⟩,
    .sector ⟨12, [21, 23, 14, 4, 10], 2⟩,
    .sector ⟨14, [4, 12, 23, 16], 3⟩,
    .sector ⟨16, [6, 14, 23, 18], 2⟩,
    .sector ⟨18, [16, 20, 6], 1⟩,
    .fan ⟨12,23,14,4⟩,
    .fan ⟨12,14,4,10⟩,
    .fan ⟨22,13,15,17⟩]
  tree := .box (.close 6 0x321021a8a8b682b632b5a175)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case23806 : FaceCase 12 Order12.bounds tab12 where
  index := 23806
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,bgc,cfKLh,cgi,dhLj,dik,ejG,eGI",12,0x88401084010040404040410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x8a48c25,0x532b38d9028,0x79d5235,0x4de12a35638,0x31443,0x39843,0x2da53,0x35e53,0x4a063,0x46673,0xb36884,0xab2e94,0x742ec4,0xb45ed4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨12, [4, 10, 21, 23, 14], 3⟩,
    .sector ⟨12, [10, 21, 23, 14, 4], 2⟩,
    .sector ⟨16, [6, 14, 23, 18], 2⟩]
  tree := .box (.close 3 0x5321213032b5)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
